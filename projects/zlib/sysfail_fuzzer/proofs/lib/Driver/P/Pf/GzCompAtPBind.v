(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzWriteDS GzZrC0b GzCompAtCP RF_mallocE RF_freeE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Gz_initAt5SP GzErrorSpecDP GzDinitBridgeSP GzCompAtCPg
  GzCompBodyTopP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require SnprintfDynSL_proof strlen_spec_r2_proof.
Open Scope Z_scope.

Section GzCompAtPBind.
  Context {rc : runConstT}.

   
  Lemma zinit_at5_P_closed : @GzZrC0b.zinit_at5 rc GzWriteDS.GZINIT_DEPTH_P GzWriteDS.GZINIT_TICKS_D.
  Proof using rc.
    exact (@Gz_initAt5SP.zinit_at5_P rc (fun _ _ => True) (fun _ _ _ _ => I)
             (@GzErrorSpecDP.gz_error_spec_s_stmtD_P rc strlen_spec_r2_proof.strlen_spec_r2 RF_mallocE.rmalloc_spec_e
                SnprintfDynSL_proof.snprintf_dyn_proofSL RF_freeE.rfree_spec_e (fun _ _ => True)
                GzWriteDS.GZERROR_DEPTH_P ltac:(vm_compute; first [ discriminate | (intro H; discriminate H) ]))
             (@GzDinitBridgeSP.dinit_gz_spec_zSP rc)).
  Qed.

   
  Theorem zcomp_at5_P_ge : forall D T, 16576 <= D -> 8 <= T -> @GzZrC0b.zcomp_at5 rc D T.
  Proof using rc.
    intros D T HD HT.
    assert (DI : GzWriteDS.GZINIT_DEPTH_P = 16400) by (vm_compute; reflexivity).
    assert (TI : GzWriteDS.GZINIT_TICKS_D = 8) by (vm_compute; reflexivity).
    apply GzCompAtCPg.zcomp_at5_of_c.
    exact (@GzCompAtCPg.zcomp_at5_c_general rc D T GzWriteDS.GZINIT_DEPTH_P GzWriteDS.GZINIT_TICKS_D 16576 1
             zinit_at5_P_closed (@GzCompBodyTopP.zcomp_body_at5_c_ok rc 16576 1 ltac:(lia) ltac:(lia))
             ltac:(rewrite DI, TI; lia)).
  Qed.

   
  Theorem zcomp_at5_P : @GzZrC0b.zcomp_at5 rc GzWriteDS.GZCOMP_DEPTH_P GzWriteDS.GZCOMP_TICKS_D.
  Proof using rc.
    apply zcomp_at5_P_ge.
    - vm_compute. first [ discriminate | (intro H; discriminate H) ].
    - vm_compute. first [ discriminate | (intro H; discriminate H) ].
  Qed.
End GzCompAtPBind.
