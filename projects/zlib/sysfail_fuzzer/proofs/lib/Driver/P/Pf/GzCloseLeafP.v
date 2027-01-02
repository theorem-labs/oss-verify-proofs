(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS GzCallP GzCloseS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section Leaf.
  Context {rc : runConstT}.

  Lemma gzclose_null_spec_s : GzCloseS.gzclose_null_spec_s_stmt psegsS AddrPS.f_gzclose.
  Proof.
    unfold GzCloseS.gzclose_null_spec_s_stmt. intros until m. intros A0.
    zstep. if_true. zstep. zstep.
    apply evt_done. unfold GzCloseS.gzclose_null_post. eexists _, _. reflexivity.
  Qed.

  Lemma gzclose_r_mis_spec_s : forall gz_defrep gz_infrep gz_rhinv,
    GzCloseS.gzclose_r_mis_spec_s_stmt psegsS AddrPS.f_gzclose_r gz_defrep gz_infrep gz_rhinv.
  Proof.
    intros gz_defrep gz_infrep gz_rhinv. unfold GzCloseS.gzclose_r_mis_spec_s_stmt.
    intros until g. intros A0 MODE HI.
    destruct HI as (REP & _ & _).
    destruct REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                     BLK & CELLS & L1 & L2 & L3 & L4 & RNG & REST & BUFS & MD & APART).
    assert (MW : gz_mode g = GZ_WRITE) by (destruct MD as [MR|MW']; [contradiction| exact MW']).
    subst p. unfold gz_cells in CELLS. rewrite MW in CELLS. unfold c4, c8 in CELLS.
    zstep. zstep. if_cases C.
    - zstep. zstep. apply evt_done. unfold GzCloseS.gzclose_r_mis_post. eexists _, _, _. reflexivity.
    - zstep. zstep. zstep. zstep. if_true. zstep. zstep.
      apply evt_done. unfold GzCloseS.gzclose_r_mis_post. eexists _, _, _. reflexivity.
  Qed.

  

  Lemma gzclose_w_mis_spec_s : forall gz_defrep gz_infrep gz_rhinv,
    GzCloseS.gzclose_w_mis_spec_s_stmt psegsS AddrPS.f_gzclose_w gz_defrep gz_infrep gz_rhinv.
  Proof.
    intros gz_defrep gz_infrep gz_rhinv. unfold GzCloseS.gzclose_w_mis_spec_s_stmt.
    intros until lo. intros A0 MODE HI MI ST ROOM AL AP.
    destruct HI as (REP & _ & _).
    destruct REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                     BLK & CELLS & L1 & L2 & L3 & L4 & RNG & REST & BUFS & MD & APART).
    assert (MR : gz_mode g = GZ_READ) by (destruct MD as [MR'|MW']; [exact MR'| contradiction]).
    subst p. unfold gz_cells in CELLS. rewrite MR in CELLS. unfold c4, c8 in CELLS.
    pose proof (bv_unsigned_in_range 64 sp) as SPR.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    zstep. carve_frame 32%nat ST. zstep. zstep. zstep.
    zstep. zstep. zstep. if_cases C.
    - zstep. zstep. zstep. zstep. release_frame FR ST (bv_unsigned sp). zstep.
      apply evt_done. unfold GzCloseS.gzclose_w_mis_post. eexists _, _, _. split; [reflexivity|].
      split; [| split; [exact MI| exact ST]].
      intros a Ha Hn. apply MU. rewrite wa_unsigned by lia. cbn [outside]. split; [lia| exact I].
    - zstep. zstep. zstep. zstep. if_true. zstep. zstep. zstep. zstep. release_frame FR ST (bv_unsigned sp). zstep.
      apply evt_done. unfold GzCloseS.gzclose_w_mis_post. eexists _, _, _. split; [reflexivity|].
      split; [| split; [exact MI| exact ST]].
      intros a Ha Hn. apply MU. rewrite wa_unsigned by lia. cbn [outside]. split; [lia| exact I].
  Qed.
End Leaf.
