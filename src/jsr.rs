// Copyright 2018-2025 the Deno authors. All rights reserved. MIT license.

use std::borrow::Cow;

use capacity_builder::CapacityDisplay;
use capacity_builder::StringAppendable;
use capacity_builder::StringType;
use serde::Deserialize;
use serde::Serialize;
use thiserror::Error;
use url::Url;

use crate::package::PackageKind;
use crate::package::PackageNv;
use crate::package::PackageNvReference;
use crate::package::PackageNvReferenceParseError;
use crate::package::PackageReq;
use crate::package::PackageReqParseError;
use crate::package::PackageReqReference;
use crate::package::PackageReqReferenceParseError;

/// A reference to a JSR package's name, version constraint, and potential sub path.
/// This contains all the information found in an npm specifier.
///
/// This wraps PackageReqReference in order to prevent accidentally
/// mixing this with other schemes.
#[derive(Clone, Debug, PartialEq, Eq, Hash, CapacityDisplay)]
pub struct JsrPackageReqReference(PackageReqReference);

impl<'a> StringAppendable<'a> for &'a JsrPackageReqReference {
  fn append_to_builder<TString: StringType>(
    self,
    builder: &mut capacity_builder::StringBuilder<'a, TString>,
  ) {
    builder.append("jsr:");
    builder.append(&self.0);
  }
}

impl JsrPackageReqReference {
  pub fn new(inner: PackageReqReference) -> Self {
    Self(inner)
  }

  pub fn from_specifier(
    specifier: &Url,
  ) -> Result<Self, PackageReqReferenceParseError> {
    Self::from_str(specifier.as_str())
  }

  #[allow(clippy::should_implement_trait)]
  pub fn from_str(
    specifier: &str,
  ) -> Result<Self, PackageReqReferenceParseError> {
    PackageReqReference::from_str(specifier, PackageKind::Jsr).map(Self)
  }

  pub fn req(&self) -> &PackageReq {
    &self.0.req
  }

  pub fn sub_path(&self) -> Option<&str> {
    self.0.sub_path.as_deref()
  }

  /// Package sub path normalized as a JSR export name.
  pub fn export_name(&self) -> Cow<'_, str> {
    normalized_export_name(self.sub_path())
  }

  pub fn into_inner(self) -> PackageReqReference {
    self.0
  }
}

/// An JSR package name and version with a potential subpath.
///
/// This wraps PackageNvReference in order to prevent accidentally
/// mixing this with other schemes.
#[derive(
  Debug, Clone, PartialOrd, Ord, PartialEq, Eq, Hash, CapacityDisplay,
)]
pub struct JsrPackageNvReference(PackageNvReference);

impl JsrPackageNvReference {
  pub fn new(inner: PackageNvReference) -> Self {
    Self(inner)
  }

  pub fn from_specifier(
    specifier: &Url,
  ) -> Result<Self, PackageNvReferenceParseError> {
    Self::from_str(specifier.as_str())
  }

  #[allow(clippy::should_implement_trait)]
  pub fn from_str(nv: &str) -> Result<Self, PackageNvReferenceParseError> {
    PackageNvReference::from_str(nv, PackageKind::Jsr).map(Self)
  }

  pub fn as_specifier(&self) -> Url {
    self.0.as_specifier(PackageKind::Jsr)
  }

  pub fn nv(&self) -> &PackageNv {
    &self.0.nv
  }

  pub fn sub_path(&self) -> Option<&str> {
    self.0.sub_path.as_deref()
  }

  /// Package sub path normalized as a JSR export name.
  pub fn export_name(&self) -> Cow<'_, str> {
    normalized_export_name(self.sub_path())
  }

  pub fn into_inner(self) -> PackageNvReference {
    self.0
  }
}

impl<'a> StringAppendable<'a> for &'a JsrPackageNvReference {
  fn append_to_builder<TString: StringType>(
    self,
    builder: &mut capacity_builder::StringBuilder<'a, TString>,
  ) {
    builder.append("jsr:");
    builder.append(&self.0);
  }
}

impl Serialize for JsrPackageNvReference {
  fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
  where
    S: serde::Serializer,
  {
    serializer.serialize_str(&self.to_string())
  }
}

impl<'de> Deserialize<'de> for JsrPackageNvReference {
  fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
  where
    D: serde::Deserializer<'de>,
  {
    let text: Cow<'de, str> = Deserialize::deserialize(deserializer)?;
    match Self::from_str(&text) {
      Ok(req) => Ok(req),
      Err(err) => Err(serde::de::Error::custom(err)),
    }
  }
}

pub fn normalized_export_name(sub_path: Option<&str>) -> Cow<'_, str> {
  let Some(sub_path) = sub_path else {
    return Cow::Borrowed(".");
  };
  if sub_path.is_empty() || matches!(sub_path, "/" | ".") {
    Cow::Borrowed(".")
  } else {
    let sub_path = sub_path.strip_suffix('/').unwrap_or(sub_path);
    if sub_path.starts_with("./") {
      Cow::Borrowed(sub_path)
    } else {
      let sub_path = sub_path.strip_prefix('/').unwrap_or(sub_path);
      Cow::Owned(format!("./{}", sub_path))
    }
  }
}

#[derive(Error, Debug, Clone, deno_error::JsError)]
pub enum JsrDepPackageReqParseError {
  #[class(type)]
  #[error("Unexpected JSR dependency scheme '{}'. Expected 'npm:' or 'jsr:'", .0)]
  NotExpectedScheme(String),
  #[class(inherit)]
  #[error(transparent)]
  PackageReqParse(#[from] PackageReqParseError),
}

/// A package constraint for a JSR dependency which could be from npm or JSR.
#[derive(
  Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, CapacityDisplay,
)]
pub struct JsrDepPackageReq {
  pub kind: PackageKind,
  pub req: PackageReq,
}

impl<'a> StringAppendable<'a> for &'a JsrDepPackageReq {
  fn append_to_builder<TString: StringType>(
    self,
    builder: &mut capacity_builder::StringBuilder<'a, TString>,
  ) {
    builder.append(self.kind.scheme_with_colon());
    builder.append(&self.req);
  }
}

impl Serialize for JsrDepPackageReq {
  fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
  where
    S: serde::Serializer,
  {
    serializer.serialize_str(&self.to_string_normalized())
  }
}

impl<'de> Deserialize<'de> for JsrDepPackageReq {
  fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
  where
    D: serde::Deserializer<'de>,
  {
    let text: Cow<'de, str> = Deserialize::deserialize(deserializer)?;
    match Self::from_str_normalized(&text) {
      Ok(req) => Ok(req),
      Err(err) => Err(serde::de::Error::custom(err)),
    }
  }
}

impl JsrDepPackageReq {
  pub fn jsr(req: PackageReq) -> Self {
    Self {
      kind: PackageKind::Jsr,
      req,
    }
  }

  pub fn npm(req: PackageReq) -> Self {
    Self {
      kind: PackageKind::Npm,
      req,
    }
  }

  #[allow(clippy::should_implement_trait)]
  pub fn from_str(text: &str) -> Result<Self, JsrDepPackageReqParseError> {
    Self::from_str_inner(text, PackageReq::from_str)
  }

  pub fn from_str_loose(
    text: &str,
  ) -> Result<Self, JsrDepPackageReqParseError> {
    Self::from_str_inner(text, PackageReq::from_str_loose)
  }

  pub fn from_str_normalized(
    text: &str,
  ) -> Result<Self, JsrDepPackageReqParseError> {
    Self::from_str_inner(text, PackageReq::from_str_normalized)
  }

  fn from_str_inner(
    text: &str,
    parse_req: impl FnOnce(&str) -> Result<PackageReq, PackageReqParseError>,
  ) -> Result<Self, JsrDepPackageReqParseError> {
    if let Some(req) = text.strip_prefix("jsr:") {
      Ok(Self::jsr(parse_req(req)?))
    } else if let Some(req) = text.strip_prefix("npm:") {
      Ok(Self::npm(parse_req(req)?))
    } else {
      Err(JsrDepPackageReqParseError::NotExpectedScheme(
        text
          .split_once(':')
          .map(|(scheme, _)| scheme)
          .unwrap_or(text)
          .to_string(),
      ))
    }
  }

  /// Outputs a normalized string representation of this dependency.
  ///
  /// Note: The normalized string is not safe for a URL. It's best used for serialization.
  pub fn to_string_normalized(&self) -> crate::StackString {
    capacity_builder::StringBuilder::build(|builder| {
      builder.append(self.kind.scheme_with_colon());
      builder.append(&self.req.name);
      builder.append('@');
      builder.append(self.req.version_req.inner());
    })
    .unwrap()
  }
}

#[cfg(test)]
mod test {
  use crate::package::PackageReqReferenceInvalidWithVersionParseError;

  use super::*;

  #[test]
  fn jsr_req_ref() {
    {
      let req_ref = JsrPackageReqReference::from_specifier(
        &Url::parse("jsr:/foo").unwrap(),
      )
      .unwrap();
      assert_eq!(req_ref.req().name, "foo");
      assert_eq!(req_ref.req().version_req.to_string(), "*");
      assert_eq!(req_ref.sub_path(), None);
    }
    {
      let req_ref =
        JsrPackageReqReference::from_str("jsr:foo@1/mod.ts").unwrap();
      assert_eq!(req_ref.req().name, "foo");
      assert_eq!(req_ref.req().version_req.to_string(), "1");
      assert_eq!(req_ref.sub_path(), Some("mod.ts"));
    }
    {
      let req_ref =
        JsrPackageReqReference::from_str("jsr:@scope/foo@^1.0.0/mod.ts")
          .unwrap();
      assert_eq!(req_ref.req().name, "@scope/foo");
      assert_eq!(req_ref.req().version_req.to_string(), "^1.0.0");
      assert_eq!(req_ref.sub_path(), Some("mod.ts"));
    }
    {
      // url percent-encodes `^` in hierarchical paths
      let req_ref = JsrPackageReqReference::from_specifier(
        &Url::parse("jsr:/@scope/foo@%5E1.0.0/mod%20file.ts").unwrap(),
      )
      .unwrap();
      assert_eq!(req_ref.req().name, "@scope/foo");
      assert_eq!(req_ref.req().version_req.to_string(), "^1.0.0");
      assert_eq!(req_ref.sub_path(), Some("mod%20file.ts"));
    }
    {
      assert_eq!(
        JsrPackageReqReference::from_str("jsr:@std/testing/bdd@1").unwrap_err(),
        PackageReqReferenceParseError::InvalidPathWithVersion(Box::new(
          PackageReqReferenceInvalidWithVersionParseError {
            kind: PackageKind::Jsr,
            current: "@std/testing/bdd@1".to_string(),
            suggested: "@std/testing@1/bdd".to_string(),
          }
        )),
      );
    }
  }

  #[test]
  fn jsr_nv_ref() {
    {
      let nv_ref = JsrPackageNvReference::from_specifier(
        &Url::parse("jsr:/foo@1.0.0").unwrap(),
      )
      .unwrap();
      assert_eq!(nv_ref.nv().name, "foo");
      assert_eq!(nv_ref.nv().version.to_string(), "1.0.0");
      assert_eq!(nv_ref.sub_path(), None);
      assert_eq!(nv_ref.as_specifier().as_str(), "jsr:/foo@1.0.0");
    }
    {
      let nv_ref =
        JsrPackageNvReference::from_str("jsr:foo@1.0.0/mod.ts").unwrap();
      assert_eq!(nv_ref.nv().name, "foo");
      assert_eq!(nv_ref.nv().version.to_string(), "1.0.0");
      assert_eq!(nv_ref.sub_path(), Some("mod.ts"));
      assert_eq!(nv_ref.as_specifier().as_str(), "jsr:/foo@1.0.0/mod.ts");
    }
    {
      let nv_ref =
        JsrPackageNvReference::from_str("jsr:@scope/foo@1.0.0/mod.ts").unwrap();
      assert_eq!(nv_ref.nv().name, "@scope/foo");
      assert_eq!(nv_ref.nv().version.to_string(), "1.0.0");
      assert_eq!(nv_ref.sub_path(), Some("mod.ts"));
      assert_eq!(
        nv_ref.as_specifier().as_str(),
        "jsr:/@scope/foo@1.0.0/mod.ts"
      );
    }
  }

  #[test]
  fn jsr_dep_package_req_display() {
    assert_eq!(
      JsrDepPackageReq::jsr(PackageReq::from_str("b@1").unwrap()).to_string(),
      "jsr:b@1"
    );
    assert_eq!(
      JsrDepPackageReq::npm(PackageReq::from_str("c@1").unwrap()).to_string(),
      "npm:c@1"
    );
  }

  #[test]
  fn test_normalized_export_name() {
    fn run_test(sub_path: &str, expected: &str) {
      assert_eq!(normalized_export_name(Some(sub_path)), expected);
    }

    run_test("mod.ts", "./mod.ts");
    run_test("test/", "./test");
    run_test("./test/", "./test");
    run_test("./test", "./test");
    run_test("/test", "./test");
    run_test("", ".");
  }

  #[test]
  fn test_jsr_dep_pkg_req_from_str() {
    {
      let result = JsrDepPackageReq::from_str("jsr:a@^1.0").unwrap();
      assert_eq!(result.kind, PackageKind::Jsr);
      assert_eq!(result.req.to_string(), "a@^1.0");
    }
    {
      let result = JsrDepPackageReq::from_str("npm:a@^1.0").unwrap();
      assert_eq!(result.kind, PackageKind::Npm);
      assert_eq!(result.req.to_string(), "a@^1.0");
    }
    {
      let err = JsrDepPackageReq::from_str("other:a@^1.0").unwrap_err();
      match err {
        JsrDepPackageReqParseError::NotExpectedScheme(scheme) => {
          assert_eq!(scheme, "other");
        }
        _ => unreachable!(),
      }
    }
  }

  #[test]
  fn test_jsr_dep_pkg_req_serializable() {
    fn run_test(text: &str) {
      let start = JsrDepPackageReq::from_str_loose(text).unwrap();
      let value = serde_json::to_value(&start).unwrap();
      let deserialized: JsrDepPackageReq =
        serde_json::from_value(value).unwrap();
      assert_eq!(deserialized, start);
    }

    run_test("jsr:a@1");
    run_test("npm:a@1");
    run_test("npm:a@1 - 1.5");
    run_test("npm:a@1 || 2 || 3");
  }

  #[test]
  fn test_jsr_dep_pkg_req_normalized() {
    #[track_caller]
    fn run_test(text: &str, expected: &str) {
      let start = JsrDepPackageReq::from_str_loose(text).unwrap();
      let normalized = start.to_string_normalized();
      assert_eq!(normalized, expected);
      // ensure it works when parsing back as loose
      assert_eq!(
        JsrDepPackageReq::from_str_loose(&normalized).unwrap(),
        start
      );
    }

    // the main tests for this are done on RangeSet
    run_test("jsr:a", "jsr:a@*");
    run_test("jsr:a@^1.0", "jsr:a@1");
    run_test("jsr:a@1.2.3 || 1.4.5", "jsr:a@1.2.3 || 1.4.5"); // note: this is the serialized form--it's not a url
  }

  #[test]
  fn serialize_deserialize_tag_package_req_with_v() {
    // note: this specifier is a tag and not a version
    let package_req = JsrDepPackageReq::from_str("npm:test@v1.0").unwrap();
    assert!(package_req.req.version_req.tag().is_some());
    let json = serde_json::to_string(&package_req).unwrap();
    assert_eq!(json, "\"npm:test@v1.0\"");
    let result = serde_json::from_str::<JsrDepPackageReq>(&json).unwrap();
    assert!(result.req.version_req.tag().is_some());
    assert_eq!(result, package_req);
  }
}
