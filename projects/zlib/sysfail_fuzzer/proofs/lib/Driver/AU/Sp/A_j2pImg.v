(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import MainExport. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require MainEntry.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Mem Cells Step Frame Arr InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Nodes PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require SysfailMainStmtAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pBase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pStk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_j2pShd.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflPremA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

Definition mimg_covers (lo hi : Z) (f : mfact) : bool :=
  match f with MImg lo' hi' => (lo' <=? lo) && (hi <=? hi') | _ => false end.

 
Definition img_bytes (A : Z) (n : nat) : list byte :=
  map (fun i => match OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom asegs (wa (A + Z.of_nat i)) with
                | Some b => b | None => Z_to_bv 8 0 end) (seq 0 n).

 
Lemma rw_cells_cons2 : forall segs m A c cs,
  rw_cells segs m A [c] -> rw_cells segs m (A + Z.of_nat (csize c)) cs -> rw_cells segs m A (c :: cs).
Proof.
  intros segs m A c cs [[W1 B1] R1] [[W2 B2] R2].
  assert (L1 : length (cells_bytes [c]) = csize c).
  { rewrite (cells_bytes_length [c] W1). cbn [cells_size]. lia. }
  change (c :: cs) with ([c] ++ cs). split; [split|].
  - apply cells_wf_app. split; assumption.
  - rewrite cells_bytes_app. apply bytes_at_app. split; [exact B1|]. rewrite L1. exact B2.
  - rewrite cells_size_app. cbn [cells_size] in R1 |- *. destruct R1 as (A1 & A2 & A3). destruct R2 as (C1 & C2 & C3).
    split; [lia|]. split; [lia|]. intros i Hi.
    destruct (Z.lt_ge_cases i (Z.of_nat (csize c))) as [Hl|Hg].
    + apply A3. lia.
    + specialize (C3 (i - Z.of_nat (csize c)) ltac:(lia)).
      replace (A + Z.of_nat (csize c) + (i - Z.of_nat (csize c))) with (A + i) in C3 by lia. exact C3.
Qed.

Section JI.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.

  Lemma j_img_none : forall lo hi, existsb (mimg_covers lo hi) asan_mem_facts = true ->
    forall a : word, lo <= bv_unsigned a < hi -> m a = None.
  Proof.
    intros lo hi HE a Ha. rewrite <- (Nodes.wa_unsigned_id a).
    exact (mimg_cover asegs V m asan_mem_facts lo hi (j_mfc en inp w V m mo J) HE (bv_unsigned a) Ha).
  Qed.

  Lemma j_img_cells : forall A cs,
    existsb (mimg_covers A (A + Z.of_nat (length (cells_bytes cs)))) asan_mem_facts = true ->
    rw_bytes_b asegs A (cells_bytes cs) = true ->
    cells_wf cs -> cells_size cs = length (cells_bytes cs) ->
    0 <= A -> A + Z.of_nat (length (cells_bytes cs)) <= 2 ^ 64 ->
    rw_cells asegs m A cs.
  Proof.
    intros A cs HE HB WF SZ H0 H1.
    apply (rw_cells_recast asegs m A [CB (length (cells_bytes cs)) (cells_bytes cs)] cs).
    - apply (rw_cells_image0 asegs m A (cells_bytes cs)); [| exact HB | exact H0 | exact H1].
      intros a Ha. exact (j_img_none _ _ HE a Ha).
    - exact WF.
    - cbn [cells_bytes cbytes]. rewrite app_nil_r. reflexivity.
    - cbn [cells_size csize]. rewrite Nat.add_0_r. exact SZ.
  Qed.

  Ltac jimg := apply j_img_cells; [ vm_compute; reflexivity | vm_compute; reflexivity | cbn; repeat split; exact I
                                  | vm_compute; reflexivity | vm_compute; intro; discriminate
                                  | vm_compute; intro; discriminate ].

   
  Ltac jfact1 :=
    lazymatch goal with
    | |- rw_cells _ _ ?A [C8 (Z_to_bv 64 ?v)] =>
        exact (j_find en inp w V m mo J (MCell (ZLit A) 8 (ZLit v)) ltac:(vm_compute; reflexivity))
    | |- rw_cells _ _ ?A [C4 (Z_to_bv 64 ?v)] =>
        exact (j_find en inp w V m mo J (MCell (ZLit A) 4 (ZLit v)) ltac:(vm_compute; reflexivity))
    | |- rw_cells _ _ ?A [C1 (Z_to_bv 8 ?v)] =>
        exact (j_find en inp w V m mo J (MCell (ZLit A) 1 (ZLit v)) ltac:(vm_compute; reflexivity))
    end.
  Ltac jcell := first [ jimg | jfact1 ].
   
  Ltac jcells :=
    lazymatch goal with
    | |- rw_cells _ _ _ [_] => jcell
    | |- rw_cells _ _ ?A (?c :: _) =>
        apply rw_cells_cons2; [ jcell | let A' := eval vm_compute in (A + Z.of_nat (csize c)) in
                                         change (A + Z.of_nat (csize c)) with A'; jcells ]
    end.
  Ltac jconj := repeat (match goal with |- _ /\ _ => split end).

   
  Lemma j_amp_dslc : SysfailMainStmtAU.dslc_cellsIA m.
  Proof. unfold SysfailMainStmtAU.dslc_cellsIA. jconj; jimg. Qed.

  Lemma j_amp_stdout_ptr : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.astdout_ptr_cells m.
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.astdout_ptr_cells,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.A_GOT_STDOUT,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.A_STDOUT_CONST.
    jconj; jcells.
  Qed.

  Lemma j_amp_artc : ABase.artcells m.
  Proof.
    unfold ABase.artcells. jconj; [jcells ..|].
    exact (A_j2pShd.j_relro_sh en inp w V m mo J).
  Qed.

  Lemma j_amp_relro : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflPremA.relro_noneA m.
  Proof.
    intros i Hi. unfold ABase.ARELRO_LO, ABase.ARELRO_HI in Hi.
     
    assert (B : 0 <= AddrAUS.seg2_lo /\ AddrAUS.seg2_hi <= 2 ^ 64) by (split; vm_compute; intro; discriminate).
    apply (j_img_none AddrAUS.seg2_lo AddrAUS.seg2_hi ltac:(vm_compute; reflexivity)). rewrite wa_unsigned by lia. lia.
  Qed.
End JI.
