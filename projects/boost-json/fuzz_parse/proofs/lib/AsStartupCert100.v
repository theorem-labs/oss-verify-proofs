(* Machine-generated data computed from the task's compiled program image (decoder-built tables and encoded data blocks); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: lemmas added for the revision. *)
(* Modified by Theorem Labs, 2026-12: the shape and the certificate for each CONFIG_RSEQ value stand in AsStartupCert100_r0.v and AsStartupCert100_r1.v; this file binds their names. *)
(* Modified by Theorem Labs, 2026-12: only the two files whose names it binds are loaded. *)
(* [comment removed for export] *)
From OSSVerify.Proofs.boost_json.fuzz_parse.lib Require AsStartupCert100_r0 AsStartupCert100_r1.

Notation startup_shape_r0 := AsStartupCert100_r0.startup_shape_r0.
Notation startup_shape_holes_r0 := AsStartupCert100_r0.startup_shape_holes_r0.
Notation startup_cert_r0 := AsStartupCert100_r0.startup_cert_r0.
Notation startup_shape_r1 := AsStartupCert100_r1.startup_shape_r1.
Notation startup_shape_holes_r1 := AsStartupCert100_r1.startup_shape_holes_r1.
Notation startup_cert_r1 := AsStartupCert100_r1.startup_cert_r1.
