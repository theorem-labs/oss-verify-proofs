(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Arr Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import Shadow ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg ShadowA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA GlobShzA Segs6a AsanMemset6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShzHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA Require Import CkAImg CkATables CkAShadow CkAIface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Module RCA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.
Module SHA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.
Module GSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.
Module AST := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.
Module SKA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.

 
Tactic Notation "showck" string(tag) := idtac tag; match goal with |- ?G => idtac G end; fail 1.

 
Lemma ckb_segs : asegs = DAUSImg.psegsAUS.
Proof. reflexivity. Qed.

 
 
 
Lemma ckb_rt_cellsA : forall m, RCA.rt_cellsA m -> rt_got m /\ rt_shbase m.
Proof.
  intros m H. unfold RCA.rt_cellsA in H. destruct H as (SB & _).
  unfold SHA.shbase_ok in SB. destruct SB as [G V].
  split.
  - first [ exact G | (unfold SHA.A_SHGOT, SHA.A_SHVAR in G; exact G) | showck "RTGOT" ].
  - first [ exact V | (unfold SHA.A_SHVAR, SHA.SHB in V; exact V)
          | (unfold SHA.A_SHVAR, SHA.SHB in V; vm_compute in V |- *; exact V) | showck "RTSHB" ].
Qed.

 
 
 
Lemma ckb_in_globalsA : forall P n,
  existsb (fun g => (fst g =? P) && (snd g =? n)) GSA.ASAN_GLOBALS_A = true -> In (P, n) GSA.ASAN_GLOBALS_A.
Proof.
  intros P n H. apply existsb_exists in H as ((P' & n') & HI & HE). cbn [fst snd] in HE.
  apply andb_prop in HE as [E1 E2]. apply Z.eqb_eq in E1. apply Z.eqb_eq in E2. subst. exact HI.
Qed.

Lemma ckb_tabsA : forall m, AST.glob_shzSAU m ->
  SHA.shz0 DAUSImg.psegsAUS m AddrAUS.d_crc_table 1024
  /\ SHA.shz0 DAUSImg.psegsAUS m AddrAUS.d_crc_braid_table 4096
  /\ SHA.shz0 DAUSImg.psegsAUS m AddrAUS.d_x2n_table 128.
Proof.
  intros m G. unfold AST.glob_shzSAU in G. destruct G as (TAB & _).
  split; [| split].
  - apply (GSA.glob_shz0A m _ _ TAB); [apply ckb_in_globalsA; vm_compute; reflexivity | unfold GSA.relro_globA; lia | reflexivity].
  - apply (GSA.glob_shz0A m _ _ TAB); [apply ckb_in_globalsA; vm_compute; reflexivity | unfold GSA.relro_globA; lia | reflexivity].
  - apply (GSA.glob_shz0A m _ _ TAB); [apply ckb_in_globalsA; vm_compute; reflexivity | unfold GSA.relro_globA; lia | reflexivity].
Qed.

 
 
 
Lemma ckb_imgA : forall (F : AST.actxA) RNG, AST.fpA F RNG -> rng_aimg RNG /\ rng_aimg_sh RNG.
Proof.
  intros F RNG FP. unfold AST.fpA in FP. destruct FP as (_ & _ & FI & FIS & _).
  split.
  - first [ exact FI | (vm_compute in FI |- *; exact FI) | showck "AIMG" ].
  - first [ exact FIS | (unfold SHA.shadow_of, SHA.SHB in FIS; exact FIS)
          | (unfold SHA.shadow_of, SHA.SHB in FIS; vm_compute in FIS |- *; exact FIS) | showck "AIMGSH" ].
Qed.

 
Lemma ckb_rng_stackA : forall (F : AST.actxA) RNG sp,
  AST.fpA F RNG -> AST.ac_lo F <= sp ->
  sp <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top (AST.ac_L F) ->
  rng RNG (AST.ac_lo F) (sp - AST.ac_lo F).
Proof.
  intros F RNG sp FP L1 L2. unfold AST.fpA in FP. destruct FP as (FS & _).
  eapply rng_sub; [exact FS| lia| lia].
Qed.

 
 
 
 
Definition ck_envA (RNG : footprint) (m : word -> option byte) (A : Z) (bs : list Z) : Prop :=
  rt_got m /\ rt_shbase m /\ ck_sh m /\ ck_buf RNG m A bs.

 
Lemma ck_envA_mu : forall RNG m m' W L A bs,
  ck_envA RNG m A bs -> munch W m m' -> wabove W L -> KHIGH <= L ->
  AddrAUS.img_hi <= L -> 0 <= A -> A + Z.of_nat (length bs) <= L ->
  ck_envA RNG m' A bs.
Proof.
  intros RNG m m' W L A bs E MU WA KH IH A0 AL.
  unfold ck_envA, ck_buf in E. destruct E as (G & S & CS & BY & FB & UP & RA & SR).
  unfold ck_envA, ck_buf.
  split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]].
  - eapply (SKA.rw_cells_munch asegs); [exact G| exact MU|].
    intros x Hx. eapply wabove_outside; [exact WA|].
    cbn [cells_size csize Nat.add] in Hx. first [lia | (vm_compute in Hx; lia) | showck "MUGOT"].
  - eapply (SKA.rw_cells_munch asegs); [exact S| exact MU|].
    intros x Hx. eapply wabove_outside; [exact WA|].
    cbn [cells_size csize Nat.add] in Hx. first [lia | (vm_compute in Hx; lia) | showck "MUSHB"].
  - exact (ck_sh_mu W L m m' CS MU WA KH).
  - eapply (SKA.bytes_at_munch asegs); [exact BY| exact MU|].
    intros i Hi. eapply wabove_outside; [exact WA|].
    rewrite ?zb_length in Hi. first [lia | showck "MUBY"].
  - exact FB.
  - eapply unpoisoned_mu; [exact UP| exact MU| exact WA| left; lia| exact KH].
  - exact RA.
  - exact SR.
Qed.

 
Lemma ck_envA_call : forall RNG m m' (sp FR : Z) A bs,
  ck_envA RNG m A bs -> munch [(sp - FR, sp)] m m' -> KHIGH <= sp - FR ->
  AddrAUS.img_hi <= sp - FR -> 0 <= A -> A + Z.of_nat (length bs) <= sp - FR ->
  ck_envA RNG m' A bs.
Proof.
  intros RNG m m' sp FR A bs E MU KH IH A0 AL.
  eapply (ck_envA_mu RNG m m' [(sp - FR, sp)] (sp - FR)); try eassumption.
  cbn. split; [lia| exact I].
Qed.

 
 
 
 
Lemma ckb_shz0_sbA : forall m P n,
  SHA.shz0 DAUSImg.psegsAUS m P n -> AddrAUS.img_hi <= SHA.shadow_of P ->
  shadow_bytes m (SHA.shadow_of P) (SHA.shadow_of P + Z.of_nat (SHA.nshz P n)) (fun _ => 0).
Proof.
  intros m P n H HI.
  pose proof (shadow_bytes_of_bytes_at DAUSImg.psegsAUS m (SHA.shadow_of P) _ (fun _ => 0) H) as SB.
  rewrite repeat_length in SB. apply SB.
  - exact (no_image_asan _ _ HI).
  - intros i Hi. rewrite ?repeat_length in Hi. rewrite nth_error_repeat by lia. reflexivity.
Qed.

Local Ltac litle := apply Z.leb_le; vm_compute; reflexivity.

Lemma ckb_ck_shA : forall m, AST.glob_shzSAU m -> ck_sh m.
Proof.
  intros m G. destruct (ckb_tabsA m G) as (T1 & T2 & T3). unfold ck_sh.
  split; [| split].
  - eapply shadow_bytes_sub; [exact (ckb_shz0_sbA m _ _ T1 ltac:(litle)) | litle | litle].
  - eapply shadow_bytes_sub; [exact (ckb_shz0_sbA m _ _ T2 ltac:(litle)) | litle | litle].
  - eapply shadow_bytes_sub; [exact (ckb_shz0_sbA m _ _ T3 ltac:(litle)) | litle | litle].
Qed.

 
 
 
Local Ltac liam := first [lia | (Z.div_mod_to_equations; lia)].

Section BufA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

   
  Lemma ckb_bufA : forall L RNG st LB m p A n P bs,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
    In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A n) LB ->
    A <= P -> P + Z.of_nat (length bs) <= A + n ->
    bytes_at asegs m P (zb bs) -> Forall (fun b => 0 <= b < 256) bs ->
    ck_buf RNG m P bs.
  Proof.
    intros L RNG st LB m p A n P bs HP IN L1 L2 BY FB.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI L RNG st LB m p A n HP IN)
      as (N1 & AR & RA & RSA & ASH & _).
    destruct AR as (AB & N0 & AT & A16).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ AB) as (AL1 & AL2 & AL3 & AL4).
    unfold ck_buf. split; [exact BY|]. split; [exact FB|].
    destruct (Nat.eq_dec (length bs) 0) as [LZ|LN].
    - rewrite LZ in *. cbn [Z.of_nat] in *. rewrite !Z.add_0_r.
      split; [apply unpoisoned_nil; lia|].
      split; [eapply rng_sub; [exact RA| lia| lia]|].
      unfold shrng. intros X; lia.
    - split.
      + apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanMemset6a.am_unpoisoned_of_shz m P (Z.of_nat (length bs)));
          [lia| lia| lia|].
        eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShzHeapA.shz_of_ablock_any
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m A n);
          [exact ASH| liam| liam| liam| liam| liam| liam].
      + split; [eapply rng_sub; [exact RA| lia| lia]|].
        eapply (shrng_sub RNG A (A + n)); [| lia | lia].
        eapply shrng_of_block; [| liam | liam].
        first [ exact RSA
              | (eapply rng_sub; [exact RSA| lia| rewrite nshad_div; liam])
              | showck "SHLEN" ].
  Qed.

   
  Lemma ckb_khighA : forall F, AST.actx_siteA F -> KHIGH <= AST.ac_lo F.
  Proof.
    intros F AOK. pose proof AOK as (_ & ALO & _).
    pose proof (@ATOP_lo rc) as AL0.
    first [ (unfold KHIGH in *; lia) | (unfold KHIGH in *; vm_compute in AL0; lia) | showck "KHIGH" ].
  Qed.

  

  Lemma ckb_envA_of : forall L RNG st LB m p A n P bs,
    RCA.rt_cellsA m -> AST.glob_shzSAU m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
    In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
          (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A n) LB ->
    A <= P -> P + Z.of_nat (length bs) <= A + n ->
    bytes_at asegs m P (zb bs) -> Forall (fun b => 0 <= b < 256) bs ->
    ck_envA RNG m P bs.
  Proof.
    intros L RNG st LB m p A n P bs RT GS HP IN L1 L2 BY FB.
    destruct (ckb_rt_cellsA m RT) as [G S].
    unfold ck_envA. split; [exact G|]. split; [exact S|]. split; [exact (ckb_ck_shA m GS)|].
    exact (ckb_bufA L RNG st LB m p A n P bs HP IN L1 L2 BY FB).
  Qed.
End BufA.
