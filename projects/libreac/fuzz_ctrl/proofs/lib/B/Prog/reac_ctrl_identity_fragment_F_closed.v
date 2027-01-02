(* The closed corollary of reac_ctrl_identity_fragment. It stands here and not in reac_ctrl_identity_fragment_F.v, so
   that the proof file's Require closure stays free of the files that prove the callees' contracts. *)
Require OSSVerify.Proofs.libreac.fuzz_ctrl.lib.B.Prog.reac_ctrl_identity_fragment_F.
Require OSSVerify.Proofs.libreac.fuzz_ctrl.lib.B.Prog.reac_ctrl_record_cksum_verify_F.

(* Route (C), the callee case (a Theorem Labs lane): the closed form of reac_ctrl_identity_fragment_holds_F_on.
   The narrowed statement reac_ctrl_identity_fragment_contract_F_on, at the _F_on runs its three callees' owners prove
   for this image: asan_memcpy_holds_F_on (lib/B/Prog/asan_memcpyF_on.v), bcmp_wrap_holds_F_on (lib/B/Prog/bcmp_wrap_on.v,
   taken by path from a working branch) and reac_ctrl_record_cksum_verify_holds_F_on
   (lib/B/Prog/reac_ctrl_record_cksum_verify_F.v), all three closed. *)
Require OSSVerify.Proofs.libreac.fuzz_ctrl.lib.B.Prog.asan_memcpyF_on.
Require OSSVerify.Proofs.libreac.fuzz_ctrl.lib.B.Prog.bcmp_wrap_on.
Import OSSVerify.Proofs.libreac.fuzz_ctrl.lib.B.Prog.reac_ctrl_identity_fragment_c.

Corollary reac_ctrl_identity_fragment_holds_F_closed_on : reac_ctrl_identity_fragment_contract_F_on.
Proof.
  exact (OSSVerify.Proofs.libreac.fuzz_ctrl.lib.B.Prog.reac_ctrl_identity_fragment_F.reac_ctrl_identity_fragment_holds_F_on
           OSSVerify.Proofs.libreac.fuzz_ctrl.lib.B.Prog.asan_memcpyF_on.asan_memcpy_holds_F_on
           OSSVerify.Proofs.libreac.fuzz_ctrl.lib.B.Prog.bcmp_wrap_on.bcmp_wrap_holds_F_on
           OSSVerify.Proofs.libreac.fuzz_ctrl.lib.B.Prog.reac_ctrl_record_cksum_verify_F.reac_ctrl_record_cksum_verify_holds_F_on).
Qed.
