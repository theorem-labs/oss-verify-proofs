(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import MainExport. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require MainEntry.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Mem Cells Step Frame Arr InitMem RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ALayout. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ADepot.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pBase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pStk. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pSym. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pLay.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import StartupImageA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

Definition mkDj (h bk tf : Z) : ADepot.dstate :=
  ADepot.mkD 1 (fun b => if b =? bk then 1 else 0) (fun i => if i =? 1 then h else 0)
             (fun _ => 0) (fun i => if i =? 1 then 1 else 0) tf.

Lemma BUD_le0 : forall U hs n, ADepot.BUD U hs n <= ADepot.BUD U (fun _ => 0) 0.
Proof.
  induction U as [|u U IH]; intros hs n; cbn [ADepot.BUD ADepot.has_hash]; [lia|].
  specialize (IH hs n). destruct (ADepot.has_hash hs n (ADepot.hashU u)); unfold ADepot.ucost; lia.
Qed.
Lemma CNT_le0 : forall U hs n, ADepot.CNT U hs n <= ADepot.CNT U (fun _ => 0) 0.
Proof.
  induction U as [|u U IH]; intros hs n; cbn [ADepot.CNT ADepot.has_hash]; [lia|].
  specialize (IH hs n). destruct (ADepot.has_hash hs n (ADepot.hashU u)); lia.
Qed.

Lemma mkDj_wf : forall U h bk tf, ADepot.bkt h = bk -> 0 <= bk < 1048576 -> 0 <= h < 18446744073709551616 ->
  0 <= tf <= 3 -> 3 + ADepot.BUD U (fun _ => 0) 0 < 1048576 -> 1 + ADepot.CNT U (fun _ => 0) 0 < 65536 ->
  ADepot.dwf U (mkDj h bk tf).
Proof.
  intros U h bk tf Hbk Hb0 Hh Htf HB HC. subst bk. unfold ADepot.dwf.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
  - change (ADepot.dN (mkDj h (ADepot.bkt h) tf)) with 1. lia.
  - unfold ADepot.lk_ok. cbn [ADepot.dN ADepot.dlk mkDj]. intros i Hi. lia.
  - intros b Hb. cbn [ADepot.dN ADepot.dhd ADepot.dhs mkDj]. destruct (Z.eqb_spec b (ADepot.bkt h)) as [->|NE].
    + cbv beta iota. split; [lia|]. intros _. reflexivity.
    + cbv beta iota. split; [lia | intros H; exfalso; apply H; reflexivity].
  - intros i Hi. cbn [ADepot.dN mkDj] in Hi. assert (i = 1) by lia. subst i.
    change (ADepot.dhs (mkDj h (ADepot.bkt h) tf) 1) with h. change (ADepot.dsid (mkDj h (ADepot.bkt h) tf) 1) with 1.
    change (ADepot.dlk (mkDj h (ADepot.bkt h) tf) 1) with 0.
    change (2 ^ 64) with 18446744073709551616. change (2 ^ 32) with 4294967296.
    split; [lia|]. split; [lia|]. intros H; exfalso; apply H; reflexivity.
  - intros i Hi. cbn [ADepot.dN mkDj] in Hi. assert (i = 1) by lia. subst i.
    change (ADepot.dhs (mkDj h (ADepot.bkt h) tf) 1) with h.
    change (ADepot.dhd (mkDj h (ADepot.bkt h) tf) (ADepot.bkt h))
      with (if ADepot.bkt h =? ADepot.bkt h then 1 else 0).
    rewrite Z.eqb_refl. change (ADepot.dlk (mkDj h (ADepot.bkt h) tf)) with (fun _ : Z => 0).
    vm_compute. left. reflexivity.
  - change (ADepot.dtf (mkDj h (ADepot.bkt h) tf)) with tf. lia.
  - change (ADepot.dtf (mkDj h (ADepot.bkt h) tf)) with tf.
    pose proof (BUD_le0 U (ADepot.dhs (mkDj h (ADepot.bkt h) tf)) (Z.to_nat (ADepot.dN (mkDj h (ADepot.bkt h) tf)))).
    lia.
  - assert (E : ADepot.dN (mkDj h (ADepot.bkt h) tf) = 1) by reflexivity.
    pose proof (CNT_le0 U (ADepot.dhs (mkDj h (ADepot.bkt h) tf)) (Z.to_nat (ADepot.dN (mkDj h (ADepot.bkt h) tf)))).
    lia.
Qed.

Lemma rw_cells_of_bytes : forall (m : mem) A bs, 0 <= A -> A + Z.of_nat (length bs) <= 2 ^ 64 ->
  (forall i, (i < length bs)%nat ->
     mrd asegs m (wa (A + Z.of_nat i)) = nth_error bs i /\ wview asegs m (wa (A + Z.of_nat i)) <> None) ->
  rw_cells asegs m A [CB (length bs) bs].
Proof.
  intros m A bs H0 H1 K. split; [split|].
  - cbn. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. split; [lia|]. split; [lia|].
    intros i Hi. exact (proj1 (K i Hi)).
  - cbn [cells_size csize]. rewrite Nat.add_0_r. split; [lia|]. split; [lia|].
    intros i Hi. replace i with (Z.of_nat (Z.to_nat i)) by lia. exact (proj2 (K (Z.to_nat i) ltac:(lia))).
Qed.

Lemma stk_of_cell : forall (m : mem) A c, rw_cells asegs m A [c] -> stk asegs m A (A + Z.of_nat (csize c)).
Proof.
  intros m A c H. pose proof (stk_of_rw_cells asegs m A [c] H) as S. cbn [cells_size] in S.
  rewrite Nat.add_0_r in S. exact S.
Qed.

Section JDEP.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.
  Hypothesis HAT : ATOP = bv_unsigned (en_sp en) - 8388608.
  Variable U : list (list Z).
  Hypothesis HU : (length U <= 4096)%nat.

  Lemma j_mfw : Forall (mfact_ok asegs V m) (MainEntry.asan_mem_facts_w w).
  Proof. pose proof (j_mf _ _ _ _ _ _ J) as H. apply Forall_app in H. exact (proj2 H). Qed.
  Lemma j_find_w1 : w = true -> forall f, existsb (mfact_eqb f) asan_mem_facts_w1 = true -> mfact_ok asegs V m f.
  Proof. intros Hw f H. pose proof j_mfw as M. rewrite Hw in M. exact (mfact_find asegs V m _ f M H). Qed.
  Lemma j_find_w2 : w = false -> forall f, existsb (mfact_eqb f) asan_mem_facts_w2 = true -> mfact_ok asegs V m f.
  Proof. intros Hw f H. pose proof j_mfw as M. rewrite Hw in M. exact (mfact_find asegs V m _ f M H). Qed.
  Lemma j_img_none_w : forall fs, Forall (mfact_ok asegs V m) fs -> forall lo hi, existsb (mimg_covers lo hi) fs = true ->
    forall x, lo <= x < hi -> m (wa x) = None.
  Proof. intros fs M lo hi HE x Hx. exact (mimg_cover asegs V m fs lo hi M HE x Hx). Qed.

  Lemma j_tab_gen : forall bk, 0 <= bk < 1048576 ->
    rw_cells asegs m (ADepot.TAB + 4 * bk) [C4 (Z_to_bv 64 1)] ->
    (forall x, ADepot.TAB <= x < ADepot.TAB + 4 * 2 ^ 20 -> ~ (ADepot.TAB + 4 * bk <= x < ADepot.TAB + 4 * bk + 4) -> m (wa x) = None) ->
    forall b, 0 <= b < 1048576 -> rw_cells asegs m (ADepot.TAB + 4 * b) [C4 (Z_to_bv 64 (if b =? bk then 1 else 0))].
  Proof.
    intros bk Hbk HC HN b Hb. destruct (Z.eqb_spec b bk) as [->|NE]; [exact HC|].
    apply (rw_cells_recast asegs m _ [CB 4 (repeat (Z_to_bv 8 0) 4)]).
    - change 4%nat with (length (repeat (Z_to_bv 8 0) 4)) at 1.
      apply rw_cells_of_bytes; [unfold ADepot.TAB; lia | rewrite repeat_length; unfold ADepot.TAB; lia |].
      intros i Hi. rewrite repeat_length in Hi. rewrite nth_error_repeat by lia.
      assert (R : ADepot.TAB <= ADepot.TAB + 4 * b + Z.of_nat i < ADepot.TAB + 4 * 2 ^ 20) by (change (2 ^ 20) with 1048576; lia).
      pose proof (HN _ R ltac:(lia)) as N0.
      destruct (tab_img_zero (ADepot.TAB + 4 * b + Z.of_nat i) ltac:(unfold ADepot.TAB; change (2 ^ 22) with (4 * 1048576); lia)) as [R1 W1]. split.
      + unfold mrd. rewrite N0. exact R1.
      + unfold wview in W1 |- *. rewrite N0. exact W1.
    - cbn; repeat split; exact I.
    - vm_compute. reflexivity.
    - reflexivity.
  Qed.

  Lemma j_dlayout : ADepot.dlayout (jL (bv_unsigned (en_sp en)) V U).
  Proof.
    pose proof (j_alayout_ok en inp w V m mo J HAT U HU) as AO.
    pose proof (ALayout.ao_nodes _ AO) as N. pose proof (ALayout.ao_store _ AO) as S.
    pose proof (ALayout.ad_nodes_store _ AO) as D.
    pose proof (ALayout.aobj_img _ _ N ltac:(lia)) as NI. pose proof (ALayout.aobj_img _ _ S ltac:(lia)) as SI.
    destruct N as (N1 & _ & N3 & _). destruct S as (S1 & _ & S3 & _). unfold ALayout.adisj in D.
    unfold ADepot.dlayout. repeat (match goal with |- _ /\ _ => split end); assumption.
  Qed.

  Lemma jf_ssptr : mfact_ok asegs V m (MCell (ZLit ADepot.SSPTR) 8 (ZMul (ZLit 4096) (ZV 454))).
  Proof. exact (j_find en inp w V m mo J (MCell (ZLit ADepot.SSPTR) 8 (ZMul (ZLit 4096) (ZV 454))) ltac:(vm_compute; reflexivity)). Qed.
  Lemma jf_nuniq : mfact_ok asegs V m (MCell (ZLit ADepot.NUNIQ) 4 (ZLit 1)).
  Proof. exact (j_find en inp w V m mo J (MCell (ZLit ADepot.NUNIQ) 4 (ZLit 1)) ltac:(vm_compute; reflexivity)). Qed.
  Lemma jf_map1 : mfact_ok asegs V m (MCell (ZLit ADepot.MAP1) 8 (ZMul (ZLit 4096) (ZV 453))).
  Proof. exact (j_find en inp w V m mo J (MCell (ZLit ADepot.MAP1) 8 (ZMul (ZLit 4096) (ZV 453))) ltac:(vm_compute; reflexivity)). Qed.
  Lemma jf_pc8 : mfact_ok asegs V m (MCell (ZAdd (ZMul (ZLit 4096) (ZV 454)) (ZLit 8)) 8
                   (ZLit (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f___asan_register_globals + 0xd0))).
  Proof.
    exact (j_find en inp w V m mo J (MCell (ZAdd (ZMul (ZLit 4096) (ZV 454)) (ZLit 8)) 8
             (ZLit (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f___asan_register_globals + 0xd0))) ltac:(vm_compute; reflexivity)).
  Qed.

  Lemma j_al_nodes : ABase.al_nodes (jL (bv_unsigned (en_sp en)) V U) = 4096 * V 453%nat.
  Proof. unfold ABase.al_nodes, jL. cbn [ABase.al_V]. rewrite jV_485. reflexivity. Qed.

  Lemma j_al_store : ABase.al_store (jL (bv_unsigned (en_sp en)) V U) = 4096 * V 454%nat.
  Proof. unfold ABase.al_store, jL. cbn [ABase.al_V]. rewrite jV_486. reflexivity. Qed.

  Lemma j_zeroc_stk : forall a n, 0 <= n -> mfact_ok asegs V m (MZeroC a n) -> stk asegs m (zv V a) (zv V a + n).
  Proof.
    intros a n Hn F. cbn [mfact_ok] in F. apply stk_of_cell in F. cbn [csize] in F. rewrite Z2Nat.id in F by lia. exact F.
  Qed.

  Lemma j_nodes_stk : forall h bk tf, stk asegs m (ABase.al_nodes (jL (bv_unsigned (en_sp en)) V U)
                                                   + 16 * (ADepot.dN (mkDj h bk tf) + 1))
                                         (ABase.al_nodes (jL (bv_unsigned (en_sp en)) V U) + 1048576).
  Proof.
    intros h bk tf. rewrite j_al_nodes.
    change (ADepot.dN (mkDj h bk tf)) with 1.
    pose proof (j_zeroc_stk _ (1048576 - 32) ltac:(lia)
                  (j_find en inp w V m mo J (MZeroC (ZAdd (ZMul (ZLit 4096) (ZV 453)) (ZLit 32)) (1048576 - 32))
                     ltac:(vm_compute; reflexivity))) as F.
    cbn [zv] in F.
    replace (4096 * V 453%nat + 16 * (1 + 1)) with (4096 * V 453%nat + 32) by ring.
    replace (4096 * V 453%nat + 1048576) with (4096 * V 453%nat + 32 + (1048576 - 32)) by ring. exact F.
  Qed.

  Ltac jconj := repeat (match goal with |- _ /\ _ => split end).

Local Definition fact_lit (a : zexp) (fs : list mfact) : Z :=
  match find (fun f => match f with MCell a' _ (ZLit _) => zexp_eqb a a' | _ => false end) fs with
  | Some (MCell _ _ (ZLit v)) => v
  | _ => 0
  end.
Local Definition jd_hash1 : Z := Eval vm_compute in fact_lit (ZAdd (ZMul (ZLit 4096) (ZV 453)) (ZLit 16)) asan_mem_facts_w1.
Local Definition jd_hash2 : Z := Eval vm_compute in fact_lit (ZAdd (ZMul (ZLit 4096) (ZV 453)) (ZLit 16)) asan_mem_facts_w2.

   
  Local Definition jbk1 : Z := Eval vm_compute in ADepot.bkt jd_hash1.
  Local Definition jbk2 : Z := Eval vm_compute in ADepot.bkt jd_hash2.

  Lemma jd1_tab : w = true -> forall b, 0 <= b < 1048576 ->
    rw_cells asegs m (ADepot.TAB + 4 * b) [C4 (Z_to_bv 64 (ADepot.dhd (mkDj jd_hash1 jbk1 3) b))].
  Proof.
    intros Hw. apply (j_tab_gen jbk1 ltac:(unfold jbk1; lia)).
    - exact (j_find_w1 Hw (MCell (ZLit (ADepot.TAB + 4 * jbk1)) 4 (ZLit 1)) ltac:(vm_compute; reflexivity)).
    - intros x H1 H2. pose proof j_mfw as M. rewrite Hw in M.
      destruct (Z_lt_le_dec x (ADepot.TAB + 4 * jbk1)).
      + apply (j_img_none_w _ M (ADepot.SSTF + 0x20) (ADepot.TAB + 4 * jbk1) ltac:(vm_compute; reflexivity));
          unfold ADepot.TAB, ADepot.SSTF, jbk1, jbk2 in *; lia.
      + apply (j_img_none_w _ M (ADepot.TAB + 4 * jbk1 + 4) ADepot.NUNIQ ltac:(vm_compute; reflexivity));
          unfold ADepot.TAB, ADepot.NUNIQ, jbk1, jbk2 in *; lia.
  Qed.

  Lemma jd1_nodes : w = true -> forall i, 1 <= i <= ADepot.dN (mkDj jd_hash1 jbk1 3) ->
    rw_cells asegs m (ABase.al_nodes (jL (bv_unsigned (en_sp en)) V U) + 16 * i)
      [C8 (Z_to_bv 64 (ADepot.dhs (mkDj jd_hash1 jbk1 3) i));
       C4 (Z_to_bv 64 (ADepot.dlk (mkDj jd_hash1 jbk1 3) i));
       C4 (Z_to_bv 64 (ADepot.dsid (mkDj jd_hash1 jbk1 3) i))].
  Proof.
    intros Hw i Hi. cbn [ADepot.dN mkDj] in Hi. assert (i = 1) by lia. subst i.
    rewrite j_al_nodes.
    apply rw_cells_cons2.
    - eapply rw_cells_conv8;
        [ exact (j_find_w1 Hw (MCell (ZAdd (ZMul (ZLit 4096) (ZV 453)) (ZLit 16)) 8 (ZLit jd_hash1))
                   ltac:(vm_compute; reflexivity)) | jeq | jeq ].
    - apply rw_cells_cons2; jsym1 en inp w V m mo J.
  Qed.

  Lemma jd1_store : w = true ->
    stk asegs m (ABase.al_store (jL (bv_unsigned (en_sp en)) V U)) (ABase.al_store (jL (bv_unsigned (en_sp en)) V U) + 8388608).
  Proof.
      intros Hw. rewrite j_al_store.
      pose proof (j_find_w1 Hw (MCell (ZMul (ZLit 4096) (ZV 454)) 8 (ZLit 2)) ltac:(vm_compute; reflexivity)) as F0.
      pose proof jf_pc8 as F1.
      pose proof (j_find_w1 Hw (MCell (ZAdd (ZMul (ZLit 4096) (ZV 454)) (ZLit 16)) 8 (ZLit (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f___asan_register_elf_globals + 0x38)))
                    ltac:(vm_compute; reflexivity)) as F2.
      pose proof (j_zeroc_stk _ 8388584 ltac:(lia) (j_find_w1 Hw (MZeroC (ZAdd (ZMul (ZLit 4096) (ZV 454)) (ZLit 24)) 8388584)
                    ltac:(vm_compute; reflexivity))) as F3.
      cbn [zv] in F3.
      cbn [mfact_ok zv cellw] in F0, F1, F2.
      apply stk_of_cell in F0, F1, F2. cbn [csize] in F0, F1, F2. change (Z.of_nat 8) with 8 in F0, F1, F2.
      replace (4096 * V 454%nat + 8 + 8) with (4096 * V 454%nat + 16) in F1 by ring.
      replace (4096 * V 454%nat + 16 + 8) with (4096 * V 454%nat + 24) in F2 by ring.
      apply (stk_merge asegs m _ (4096 * V 454%nat + 8)); [exact F0| |lia].
      apply (stk_merge asegs m _ (4096 * V 454%nat + 16)); [exact F1| |lia].
      apply (stk_merge asegs m _ (4096 * V 454%nat + 24)); [exact F2| |lia].
      replace (4096 * V 454%nat + 8388608) with (4096 * V 454%nat + 24 + 8388584) by ring. exact F3.
  Qed.

  Lemma j_adepot1 : w = true -> 3 + ADepot.BUD U (fun _ => 0) 0 < 1048576 -> 1 + ADepot.CNT U (fun _ => 0) 0 < 65536 ->
    ADepot.ADEPOTi (jL (bv_unsigned (en_sp en)) V U) m.
  Proof.
    intros Hw HB HC. exists (mkDj jd_hash1 jbk1 3).
    split; [apply mkDj_wf; [vm_compute; reflexivity | unfold jbk1, jbk2; lia | split; [apply Z.leb_le | apply Z.ltb_lt]; vm_compute; reflexivity | lia | exact HB | exact HC]|].
    split; [|exact j_dlayout]. unfold ADepot.dcells. jconj.
    - exact (j_find_w1 Hw (MCell (ZLit ADepot.SSTF) 8 (ZLit 3)) ltac:(vm_compute; reflexivity)).
    - rewrite j_al_store. exact jf_ssptr.
    - exact (j_find_w1 Hw (MCell (ZLit ADepot.SSST) 4 (ZLit 3)) ltac:(vm_compute; reflexivity)).
    - exact jf_nuniq.
    - rewrite j_al_nodes. exact jf_map1.
    - exact (jd1_tab Hw).
    - exact (jd1_nodes Hw).
    - apply j_nodes_stk.
    - exact (jd1_store Hw).
  Qed.

  Lemma jd2_tab : w = false -> forall b, 0 <= b < 1048576 ->
    rw_cells asegs m (ADepot.TAB + 4 * b) [C4 (Z_to_bv 64 (ADepot.dhd (mkDj jd_hash2 jbk2 2) b))].
  Proof.
    intros Hw. apply (j_tab_gen jbk2 ltac:(unfold jbk2; lia)).
    - exact (j_find_w2 Hw (MCell (ZLit (ADepot.TAB + 4 * jbk2)) 4 (ZLit 1)) ltac:(vm_compute; reflexivity)).
    - intros x H1 H2. pose proof j_mfw as M. rewrite Hw in M.
      destruct (Z_lt_le_dec x (ADepot.TAB + 4 * jbk2)).
      + apply (j_img_none_w _ M (ADepot.SSTF + 0x20) (ADepot.TAB + 4 * jbk2) ltac:(vm_compute; reflexivity));
          unfold ADepot.TAB, ADepot.SSTF, jbk1, jbk2 in *; lia.
      + apply (j_img_none_w _ M (ADepot.TAB + 4 * jbk2 + 4) ADepot.NUNIQ ltac:(vm_compute; reflexivity));
          unfold ADepot.TAB, ADepot.NUNIQ, jbk1, jbk2 in *; lia.
  Qed.

  Lemma jd2_nodes : w = false -> forall i, 1 <= i <= ADepot.dN (mkDj jd_hash2 jbk2 2) ->
    rw_cells asegs m (ABase.al_nodes (jL (bv_unsigned (en_sp en)) V U) + 16 * i)
      [C8 (Z_to_bv 64 (ADepot.dhs (mkDj jd_hash2 jbk2 2) i));
       C4 (Z_to_bv 64 (ADepot.dlk (mkDj jd_hash2 jbk2 2) i));
       C4 (Z_to_bv 64 (ADepot.dsid (mkDj jd_hash2 jbk2 2) i))].
  Proof.
    intros Hw i Hi. cbn [ADepot.dN mkDj] in Hi. assert (i = 1) by lia. subst i.
    rewrite j_al_nodes.
    apply rw_cells_cons2.
    - eapply rw_cells_conv8;
        [ exact (j_find_w2 Hw (MCell (ZAdd (ZMul (ZLit 4096) (ZV 453)) (ZLit 16)) 8 (ZLit jd_hash2))
                   ltac:(vm_compute; reflexivity)) | jeq | jeq ].
    - apply rw_cells_cons2; jsym1 en inp w V m mo J.
  Qed.

  Lemma jd2_store : w = false ->
    stk asegs m (ABase.al_store (jL (bv_unsigned (en_sp en)) V U)) (ABase.al_store (jL (bv_unsigned (en_sp en)) V U) + 8388608).
  Proof.
      intros Hw. rewrite j_al_store.
      pose proof (j_find_w2 Hw (MCell (ZMul (ZLit 4096) (ZV 454)) 8 (ZLit 1)) ltac:(vm_compute; reflexivity)) as F0.
      pose proof jf_pc8 as F1.
      pose proof (j_zeroc_stk _ 8388592 ltac:(lia) (j_find_w2 Hw (MZeroC (ZAdd (ZMul (ZLit 4096) (ZV 454)) (ZLit 16)) 8388592)
                    ltac:(vm_compute; reflexivity))) as F3.
      cbn [zv] in F3.
      cbn [mfact_ok zv cellw] in F0, F1.
      apply stk_of_cell in F0, F1. cbn [csize] in F0, F1. change (Z.of_nat 8) with 8 in F0, F1.
      replace (4096 * V 454%nat + 8 + 8) with (4096 * V 454%nat + 16) in F1 by ring.
      apply (stk_merge asegs m _ (4096 * V 454%nat + 8)); [exact F0| |lia].
      apply (stk_merge asegs m _ (4096 * V 454%nat + 16)); [exact F1| |lia].
      replace (4096 * V 454%nat + 8388608) with (4096 * V 454%nat + 16 + 8388592) by ring. exact F3.
  Qed.

  Lemma j_adepot2 : w = false -> 3 + ADepot.BUD U (fun _ => 0) 0 < 1048576 -> 1 + ADepot.CNT U (fun _ => 0) 0 < 65536 ->
    ADepot.ADEPOTi (jL (bv_unsigned (en_sp en)) V U) m.
  Proof.
    intros Hw HB HC. exists (mkDj jd_hash2 jbk2 2).
    split; [apply mkDj_wf; [vm_compute; reflexivity | unfold jbk1, jbk2; lia | split; [apply Z.leb_le | apply Z.ltb_lt]; vm_compute; reflexivity | lia | exact HB | exact HC]|].
    split; [|exact j_dlayout]. unfold ADepot.dcells. jconj.
    - exact (j_find_w2 Hw (MCell (ZLit ADepot.SSTF) 8 (ZLit 2)) ltac:(vm_compute; reflexivity)).
    - rewrite j_al_store. exact jf_ssptr.
    - exact (j_find_w2 Hw (MCell (ZLit ADepot.SSST) 4 (ZLit 2)) ltac:(vm_compute; reflexivity)).
    - exact jf_nuniq.
    - rewrite j_al_nodes. exact jf_map1.
    - exact (jd2_tab Hw).
    - exact (jd2_nodes Hw).
    - apply j_nodes_stk.
    - exact (jd2_store Hw).
  Qed.

  Lemma j_adepot : 3 + ADepot.BUD U (fun _ => 0) 0 < 1048576 -> 1 + ADepot.CNT U (fun _ => 0) 0 < 65536 ->
    ADepot.ADEPOTi (jL (bv_unsigned (en_sp en)) V U) m.
  Proof.
    intros HB HC. destruct (bool_dec w true) as [Hw|Hw].
    - exact (j_adepot1 Hw HB HC).
    - exact (j_adepot2 (not_true_is_false w Hw) HB HC).
  Qed.
End JDEP.
