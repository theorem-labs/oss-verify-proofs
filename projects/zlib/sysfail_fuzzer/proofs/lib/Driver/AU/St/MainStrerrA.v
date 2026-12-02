(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS StrErrorStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require MainExport MainFactsAsan MainEntry.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_j2pBase.
Import ListNotations.
Open Scope Z_scope.

Module E := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainExport.
Module F := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainFactsAsan.

Local Notation SG := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs.
Local Notation SLOT := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d__ZN14__interception13real_strerrorE.
Local Notation FSTR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_strerror.

 
Definition img_over (f : E.mfact) : bool :=
  match f with E.MImg lo hi => (lo <=? SLOT) && (SLOT + 8 <=? hi) | _ => false end.
Definition wr_over (f : E.mfact) : bool :=
  match f with E.MWr (E.ZLit a) n => (a <=? SLOT) && (SLOT + 8 <=? a + n) | _ => false end.
Definition f_img : E.mfact := match List.find img_over F.asan_mem_facts with Some f => f | None => E.MImg 0 0 end.
Definition f_wr : E.mfact := match List.find wr_over F.asan_mem_facts with Some f => f | None => E.MWr (E.ZLit 0) 0 end.
Definition ilo : Z := match f_img with E.MImg lo _ => lo | _ => 0 end.
Definition ihi : Z := match f_img with E.MImg _ hi => hi | _ => 0 end.
Definition wa0 : Z := match f_wr with E.MWr (E.ZLit a) _ => a | _ => 0 end.
Definition wn0 : Z := match f_wr with E.MWr _ n => n | _ => 0 end.

Lemma f_img_eq : f_img = E.MImg ilo ihi. Proof. vm_compute. reflexivity. Qed.
Lemma f_wr_eq : f_wr = E.MWr (E.ZLit wa0) wn0. Proof. vm_compute. reflexivity. Qed.
Lemma f_img_in : existsb (E.mfact_eqb f_img) F.asan_mem_facts = true. Proof. vm_compute. reflexivity. Qed.
Lemma f_wr_in : existsb (E.mfact_eqb f_wr) F.asan_mem_facts = true. Proof. vm_compute. reflexivity. Qed.
Lemma img_bounds : ilo <= SLOT /\ SLOT + 8 <= ihi.
Proof. split; apply Z.leb_le; vm_compute; reflexivity. Qed.
Lemma wr_bounds : wa0 <= SLOT /\ SLOT + 8 <= wa0 + wn0.
Proof. split; apply Z.leb_le; vm_compute; reflexivity. Qed.

 
Lemma rom_slot : forall i, (i < 8)%nat ->
  seg_rom SG (wa (SLOT + Z.of_nat i)) = nth_error (word_to_le_bytes 8 (Z_to_bv 64 FSTR)) i.
Proof.
  intros i Hi.
  do 8 (destruct i as [|i]; [vm_compute; f_equal; apply bv_eq; reflexivity|]).
  lia.
Qed.

Lemma len_slot : length (word_to_le_bytes 8 (Z_to_bv 64 FSTR)) = 8%nat.
Proof. vm_compute. reflexivity. Qed.

Section StrerrAtMain.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : word -> option byte) (mo : Model).
  Hypothesis J : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pBase.j2at en inp w V m mo.

  Lemma strerr_slot_mainA :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs m
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d__ZN14__interception13real_strerrorE
      [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_strerror)].
  Proof.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_j2pBase.j_mf _ _ _ _ _ _ J) as HF.
    assert (HEi : existsb (E.mfact_eqb f_img)
                    (F.asan_mem_facts ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainEntry.asan_mem_facts_w w) = true)
      by (rewrite existsb_app, f_img_in; reflexivity).
    assert (HEw : existsb (E.mfact_eqb f_wr)
                    (F.asan_mem_facts ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St.MainEntry.asan_mem_facts_w w) = true)
      by (rewrite existsb_app, f_wr_in; reflexivity).
    pose proof (E.mfact_find SG V m _ f_img HF HEi) as Himg.
    pose proof (E.mfact_find SG V m _ f_wr HF HEw) as Hwr.
    rewrite f_img_eq in Himg. rewrite f_wr_eq in Hwr. cbn [E.mfact_ok E.zv] in Himg, Hwr.
    destruct img_bounds as [B1 B2]. destruct wr_bounds as [W1 W2].
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 FSTR)) with (E.cellw 8 FSTR).
    destruct (E.cellw_bytes 8 FSTR eq_refl) as (Cb & Cs & Cwf).
    split.
    - split; [cbn; split; [exact Cwf| exact I]|].
      cbn [cells_bytes]. rewrite app_nil_r, Cb.
      split; [lia|]. split; [rewrite len_slot; lia|].
      intros i Hi. rewrite len_slot in Hi.
      unfold mrd. rewrite (Himg (SLOT + Z.of_nat i)) by lia.
      exact (rom_slot i Hi).
    - cbn [cells_size]. rewrite Cs, Nat.add_0_r.
      destruct Hwr as (H1 & H2 & H3). split; [lia|]. split; [lia|].
      intros i Hi. replace (SLOT + i) with (wa0 + (SLOT - wa0 + i)) by lia. apply H3. lia.
  Qed.
End StrerrAtMain.
