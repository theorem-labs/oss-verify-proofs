(* reloc14 568ab129029a87275fa60785747f25a7 *)
(*            (ENT-H = A_infwHJRe.infw_entry2HA, part R;          ): the header record at the J6A level, the ASan
   twin of       's                 (du_hrep6 / du_obuf6 / du_hctx6).
   - hrepA6H: A_infwStmt.hrepA at m (the struct's cells and the buffers' bytes, at HA's addresses) with the record's
     ranges in live blocks becomes InflHdSA.hrepA6 at m' (stack_malloc's return): fk_keep keeps every byte of a live
     block; the struct's shadow is read again from the heap at m' (A_ientM.shz0_heapM); writability, mapping and a
     buffer's ASan window only grow. hb is the three pointers gzh_cellsA files, so hb_ofA holds.
   - hctxAH: hctxA from a digest of the record's apartness (the assembly derives it), ranges_apartA over head_rangesA
     and hfitA.
   - sh_scrH: the struct's shadow off the scratch ranges, from the struct off the fake region (blk_fakeH, from
     FrameShA.frame_hb_a). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells Mem Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameShA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_irwStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwEntry. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwHJRe. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_ientM. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_ientF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZIBA Require IbE3aA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflHdFrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).   
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation FKBo0 F := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake 0) F
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 0)).

(* ---- the record's ranges ---- *)
(** a pointer field's cell value is the pointer obuf_ptrA names *)
Lemma optr_ptrH : forall HA key o p, ZtRepA.obuf_ptrA HA key o p -> InflHdSA.optrA p o = p.
Proof. intros HA key [l|] p H; cbn in *; [reflexivity | symmetry; exact H]. Qed.

(** two ranges of an apart list, one from each part *)
Lemma apart_appH : forall (A B : list (Z * Z)) a b, ZtRepA.ranges_apartA (A ++ B) -> In a A -> In b B ->
  fst a + snd a <= fst b \/ fst b + snd b <= fst a.
Proof.
  intros A B a b AP Ha Hb.
  destruct (In_nth_error A a Ha) as (i & Ei). destruct (In_nth_error B b Hb) as (j & Ej).
  assert (Li : (i < length A)%nat) by (apply nth_error_Some; rewrite Ei; discriminate).
  apply (AP i (length A + j)%nat a b).
  - lia.
  - rewrite nth_error_app1 by exact Li. exact Ei.
  - rewrite nth_error_app2 by lia. replace (length A + j - length A)%nat with j by lia. exact Ej.
Qed.

(** head_rangesA at the pointers gzh_cellsA files *)
Lemma rec_inH : forall HA id H g ex nm cm, HA id = Some H ->
  ZtRepA.obuf_ptrA HA (ZtRepA.hkeyA id 1) (gzh_extra g) ex -> ZtRepA.obuf_ptrA HA (ZtRepA.hkeyA id 2) (gzh_name g) nm ->
  ZtRepA.obuf_ptrA HA (ZtRepA.hkeyA id 3) (gzh_comment g) cm ->
  ZtRepA.head_rangesA HA (id, g)
  = [(H, 80)] ++ ((match gzh_extra g with Some l => [(ex, Z.of_nat (length l))] | None => [] end)
                 ++ ((match gzh_name g with Some l => [(nm, Z.of_nat (length l))] | None => [] end)
                     ++ (match gzh_comment g with Some l => [(cm, Z.of_nat (length l))] | None => [] end))).
Proof.
  intros HA id H g ex nm cm EH PX PN PC. unfold ZtRepA.head_rangesA, ZtRepA.obuf_rangeA. rewrite EH.
  unfold ZtRepA.obuf_ptrA in PX, PN, PC.
  destruct (gzh_extra g), (gzh_name g), (gzh_comment g); try rewrite PX; try rewrite PN; try rewrite PC; reflexivity.
Qed.

(** the record's footprint lies inside hfpA *)
Lemma hfp_hfpAH : forall HA id H g hb x, HA id = Some H -> A_infwHJRe.hb_ofA HA id g hb ->
  InflHdSA.hfpA6 H hb g x -> A_infwStmt.hfpA HA id g x.
Proof.
  intros HA id H g [ex nm cm] x EH (PX & PN & PC) Hx. cbn [InflHdSA.hba_x InflHdSA.hba_n InflHdSA.hba_c] in PX, PN, PC.
  unfold A_infwStmt.hfpA. rewrite (rec_inH HA id H g ex nm cm EH PX PN PC).
  unfold InflHdSA.hfpA6, InflHdSA.obuf_inA in Hx. cbn [InflHdSA.hba_x InflHdSA.hba_n InflHdSA.hba_c] in Hx.
  destruct Hx as [Hx|[Hx|[Hx|Hx]]].
  - exists (H, 80). split; [left; reflexivity | cbn [fst snd]; lia].
  - destruct (gzh_extra g) as [l|]; [| destruct Hx]. exists (ex, Z.of_nat (length l)).
    split; [right; left; reflexivity | cbn [fst snd]; unfold zlength in Hx; lia].
  - destruct (gzh_name g) as [l|]; [| destruct Hx]. exists (nm, Z.of_nat (length l)).
    split; [| cbn [fst snd]; unfold zlength in Hx; lia].
    rewrite !in_app_iff. right. right. left. exact (or_introl eq_refl).
  - destruct (gzh_comment g) as [l|]; [| destruct Hx]. exists (cm, Z.of_nat (length l)).
    split; [| cbn [fst snd]; unfold zlength in Hx; lia].
    rewrite !in_app_iff. right. right. right. exact (or_introl eq_refl).
Qed.

(** hfitA is hfit *)
Lemma hfitH : forall g, A_infwStmt.hfitA g -> ZiHdKept.hfit g.
Proof. intros g H. exact H. Qed.

(* ---- the record at m' ---- *)
Section RecH.
  Context {rc : runConstT}.

  (** one struct field across the keep *)
  Lemma rec_cell4H : forall LB (m M : mem) H o x, FrameA.fk_keep LB m M -> (forall y, m y <> None -> M y <> None) ->
    (forall a, H <= a < H + 80 -> ABase.in_block LB a) -> 0 <= o -> o + 4 <= 80 ->
    rw_cells psegs m (H + o) [C4 (wz x)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell s6a_segs M (H + o) 4 x.
  Proof.
    intros LB m M H o x FK GR IN H0 H1 Hc.
    pose proof (A_ientM.rw_cells_keepM LB m M (H + o) _ Hc FK GR ltac:(intros i Hi; apply IN; cbn in Hi; lia)) as H'.
    pose proof (IbE3aA.rw_cells_cell4A M (H + o) _ 0 x H' eq_refl) as X. rewrite Z.add_0_r in X. exact X.
  Qed.

  Lemma rec_cell8H : forall LB (m M : mem) H o x, FrameA.fk_keep LB m M -> (forall y, m y <> None -> M y <> None) ->
    (forall a, H <= a < H + 80 -> ABase.in_block LB a) -> 0 <= o -> o + 8 <= 80 ->
    rw_cells psegs m (H + o) [C8 (wz x)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell s6a_segs M (H + o) 8 x.
  Proof.
    intros LB m M H o x FK GR IN H0 H1 Hc.
    pose proof (A_ientM.rw_cells_keepM LB m M (H + o) _ Hc FK GR ltac:(intros i Hi; apply IN; cbn in Hi; lia)) as H'.
    pose proof (IbE3aA.rw_cells_cell8A M (H + o) _ 0 x H' eq_refl) as X. rewrite Z.add_0_r in X. exact X.
  Qed.

  (** a buffer of hrepA (obuf_cells0A) at its filed pointer, in a live block, is InflHdSA's obufA at m' *)
  Lemma obufAH : forall (LB : list ablock) (m m' : mem) RNG HA key (o : option (list Z)) p,
    A_infwStmt.obuf_cells0A m HA key o -> ZtRepA.obuf_ptrA HA key o p ->
    (forall l, o = Some l ->
       (forall a, p <= a < p + Z.of_nat (length l) -> ABase.in_block LB a) /\ amem_rng p (Z.of_nat (length l))
       /\ AddrAU.img_hi <= p /\ A_irwStmt.slice_okIA RNG m p (Z.of_nat (length l))
       /\ (0 < Z.of_nat (length l) -> shz s6a_segs m' p (Z.of_nat (length l)))) ->
    FrameA.fk_keep LB m m' -> (forall x, m x <> None -> m' x <> None) ->
    InflHdSA.obufA m' p o.
  Proof.
    intros LB m m' RNG HA key [l|] p OC OP H2 FKK GR; [| exact I].
    destruct OC as (p' & HP' & RW & P0 & PB & PL & BY). cbn in OP. rewrite OP in HP'. injection HP' as <-.
    destruct (H2 l eq_refl) as (IN & AM & OI & SL & SZ).
    pose proof (A_ientM.rw_cells_keepM LB m m' p _ RW FKK GR ltac:(intros i Hi; apply IN; cbn in Hi; lia)) as RW'.
    destruct RW' as [[_ BA] WR].
    cbn [cells_bytes cells_size ZtRepA.zbytesA cbytes csize] in BA, WR. rewrite app_nil_r in BA.
    rewrite Nat.add_0_r in WR.
    unfold InflHdSA.obufA. unfold zlength.
    split; [exact P0|]. split; [unfold amem_rng, SHB, HIGHMEM_LO in AM; lia|]. split; [exact PL|]. split; [exact OI|].
    split; [exact AM|]. split; [exact BY|].
    split; [exact (IbE3aA.bytes_cells1A m' p l BA)|].
    split; [exact (IbE3aA.mapped_of_wr_atA m' p _ WR (or_intror OI))|].
    split; [| exact SZ].
    intros Hn. destruct (SL p (Z.of_nat (length l)) ltac:(lia) ltac:(lia) Hn) as (_ & AW & _).
    exact (InflHdFrA.asan_win_grow m m' p _ AW GR).
  Qed.

  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).

  (** hrepA at m, the record's ranges in live blocks, is hrepA6 at m' *)
  Lemma hrepA6H : forall L RNG st (LB3 : list ablk3) (FK : list ablock) (m m' : mem) F HA id H g,
    A_infwStmt.hrepA m HA id g -> HA id = Some H ->
    (forall r, In r (ZtRepA.head_rangesA HA (id, g)) ->
       A_infwStmt.in_blocksA LB3 (fst r) (snd r) /\ amem_rng (fst r) (snd r) /\ AddrAU.img_hi <= fst r
       /\ A_irwStmt.slice_okIA RNG m (fst r) (snd r)) ->
    FrameA.fk_keep (map ArmStmtA.to_ablock LB3 ++ FK) m m' -> (forall x, m x <> None -> m' x <> None) ->
    AHEAPa L RNG st (FKBo0 F :: map ArmStmtA.to_ablock LB3 ++ FK) m' ->
    exists hb, InflHdSA.hrepA6 m' H hb g /\ A_infwHJRe.hb_ofA HA id g hb.
  Proof.
    intros L RNG st LB3 FK m m' F HA id H g HR EH H2 FKK GR HM.
    destruct HR as (ID0 & (s & HS & GC) & OX & ON & OCm).
    rewrite EH in HS. injection HS as Es. subst s.
    destruct GC as (S0 & S8 & S256 & ex & nm & cm & PX & PN & PC & C0 & C8 & C16 & C20 & C24 & C32 & C36 & C40 & C48 & C56
                    & C64 & C68 & C72 & R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10).
    pose proof (rec_inH HA id H g ex nm cm EH PX PN PC) as ER.
    assert (HR0 : In (H, 80) (ZtRepA.head_rangesA HA (id, g))) by (rewrite ER; left; reflexivity).
    destruct (H2 _ HR0) as ((b & Hb & B1 & B2) & AMs & OIs & _). cbn [fst snd] in B1, B2, AMs, OIs.
    pose proof (A_ientM.blk_inM LB3 FK b H 80 Hb B1 B2) as INH.
    (* a present buffer's facts *)
    assert (BUF : forall p (l : list Z), In (p, Z.of_nat (length l)) (ZtRepA.head_rangesA HA (id, g)) ->
              (forall a, p <= a < p + Z.of_nat (length l) -> ABase.in_block (map ArmStmtA.to_ablock LB3 ++ FK) a)
              /\ amem_rng p (Z.of_nat (length l)) /\ AddrAU.img_hi <= p
              /\ A_irwStmt.slice_okIA RNG m p (Z.of_nat (length l))
              /\ (0 < Z.of_nat (length l) -> shz s6a_segs m' p (Z.of_nat (length l)))).
    { intros p l Hin. destruct (H2 _ Hin) as ((bb & Hbb & BB1 & BB2) & X2 & X3 & X4). cbn [fst snd] in *.
      split; [exact (A_ientM.blk_inM LB3 FK bb p _ Hbb BB1 BB2)|]. split; [exact X2|]. split; [exact X3|].
      split; [exact X4|].
      intros Hn. exact (A_ientM.shz_heapM AI L RNG st LB3 FK m' F p _ bb HM Hbb BB1 BB2 Hn). }
    exists (InflHdSA.HBA ex nm cm). split; [| exact (conj PX (conj PN PC))].
    unfold InflHdSA.hrepA6. cbn [InflHdSA.hba_x InflHdSA.hba_n InflHdSA.hba_c].
    rewrite (optr_ptrH _ _ _ _ PX), (optr_ptrH _ _ _ _ PN), (optr_ptrH _ _ _ _ PC).
    split; [exact S0|]. split; [exact S8|]. split; [unfold amem_rng, SHB, HIGHMEM_LO in AMs; lia|].
    split; [exact OIs|]. split; [exact AMs|].
    split.
    { (* mapped: the struct's block is writable at m' *)
      destruct b as [[bp bA] bn]. unfold ArmStmtA.ab3_addr, ArmStmtA.ab3_size in B1, B2. cbn [fst snd] in B1, B2.
      assert (Hb' : In (ArmStmtA.to_ablock (bp, bA, bn)) (FKBo0 F :: map ArmStmtA.to_ablock LB3 ++ FK))
        by (right; apply in_or_app; left; apply in_map; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI L RNG st _ m' bp bA bn HM Hb')
        as (_ & (AB1 & _) & _ & _ & _ & WRb & _).
      unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in AB1.
      apply (MemRel.mapped_sub m' bA bn H 80); [| lia | lia].
      apply (IbE3aA.mapped_of_wr_atA m' bA bn WRb). right. lia. }
    split; [exact (A_ientM.shz0_heapM AI L RNG st LB3 FK m' F H 80 b HM Hb B1 B2 ltac:(lia) ltac:(lia) S8 eq_refl)|].
    split; [exact (rec_cell4H _ m m' H 0 _ FKK GR INH ltac:(lia) ltac:(lia) C0)|].
    split; [exact (rec_cell8H _ m m' H 8 _ FKK GR INH ltac:(lia) ltac:(lia) C8)|].
    split; [exact (rec_cell4H _ m m' H 16 _ FKK GR INH ltac:(lia) ltac:(lia) C16)|].
    split; [exact (rec_cell4H _ m m' H 20 _ FKK GR INH ltac:(lia) ltac:(lia) C20)|].
    split; [exact (rec_cell8H _ m m' H 24 _ FKK GR INH ltac:(lia) ltac:(lia) C24)|].
    split; [exact (rec_cell4H _ m m' H 32 _ FKK GR INH ltac:(lia) ltac:(lia) C32)|].
    split; [exact (rec_cell4H _ m m' H 36 _ FKK GR INH ltac:(lia) ltac:(lia) C36)|].
    split; [exact (rec_cell8H _ m m' H 40 _ FKK GR INH ltac:(lia) ltac:(lia) C40)|].
    split; [exact (rec_cell4H _ m m' H 48 _ FKK GR INH ltac:(lia) ltac:(lia) C48)|].
    split; [exact (rec_cell8H _ m m' H 56 _ FKK GR INH ltac:(lia) ltac:(lia) C56)|].
    split; [exact (rec_cell4H _ m m' H 64 _ FKK GR INH ltac:(lia) ltac:(lia) C64)|].
    split; [exact (rec_cell4H _ m m' H 68 _ FKK GR INH ltac:(lia) ltac:(lia) C68)|].
    split; [exact (rec_cell4H _ m m' H 72 _ FKK GR INH ltac:(lia) ltac:(lia) C72)|].
    split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|]. split; [exact R5|].
    split; [exact R6|]. split; [exact R7|]. split; [exact R8|]. split; [exact R9|]. split; [exact R10|].
    split.
    { apply (obufAH (map ArmStmtA.to_ablock LB3 ++ FK) m m' RNG HA _ _ ex OX PX); [| exact FKK | exact GR].
      intros l El. apply BUF. rewrite ER, !in_app_iff. right. left. rewrite El. exact (or_introl eq_refl). }
    split.
    { apply (obufAH (map ArmStmtA.to_ablock LB3 ++ FK) m m' RNG HA _ _ nm ON PN); [| exact FKK | exact GR].
      intros l El. apply BUF. rewrite ER, !in_app_iff. right. right. left. rewrite El. exact (or_introl eq_refl). }
    apply (obufAH (map ArmStmtA.to_ablock LB3 ++ FK) m m' RNG HA _ _ cm OCm PC); [| exact FKK | exact GR].
    intros l El. apply BUF. rewrite ER, !in_app_iff. right. right. right. rewrite El. exact (or_introl eq_refl).
  Qed.

  (** a range inside a live heap block lies apart from the whole fake region (FrameShA.frame_hb_a) *)
  Lemma blk_fakeH : FrameShA.frame_hb_a AI -> forall L RNG st (LBall : list ablock) (m : mem) (b : ablk3) P n,
    AHEAPa L RNG st LBall m -> In (ArmStmtA.to_ablock b) LBall -> ArmStmtA.ab3_addr b <= P ->
    P + n <= ArmStmtA.ab3_addr b + ArmStmtA.ab3_size b ->
    P + n <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= P.
  Proof.
    intros FHB L RNG st LBall m [[p A] k] P n HM Hb B1 B2.
    pose proof (FHB L RNG st LBall m p A k HM Hb) as X. unfold ArmStmtA.ab3_addr, ArmStmtA.ab3_size in *. cbn in *. lia.
  Qed.
End RecH.

(* ---- hctxA ---- *)
Lemma sep_ofH : forall H p (o : option (list Z)),
  (forall l, o = Some l -> H + 80 <= p \/ p + Z.of_nat (length l) <= H) ->
  sep H 80 (match o with Some l => p | None => H end) (match o with Some l => zlength l | None => 0 end).
Proof. intros H p [l|] X; unfold sep; [unfold zlength; exact (X l eq_refl) | lia]. Qed.

Lemma osep_ofH : forall p (o : option (list Z)) q (o' : option (list Z)),
  (forall l l', o = Some l -> o' = Some l' -> p + Z.of_nat (length l) <= q \/ q + Z.of_nat (length l') <= p) ->
  InflHdSA.obuf_sepA p o q o'.
Proof. intros p [l|] q [l'|] X; cbn; try exact I. unfold sep, zlength. exact (X l l' eq_refl eq_refl). Qed.

Lemma fit_ofH : forall o mx, A_infwStmt.bfitA o mx -> InflHdSA.obuf_fitA o mx.
Proof. intros [l|] mx X; cbn in *; [unfold zlength; lia | exact I]. Qed.

Lemma osh_ofH : forall Fs p (o : option (list Z)),
  (forall l, o = Some l -> MemRel.disj_franges Fs (shadow_of p) (Z.of_nat (nshz p (Z.of_nat (length l))))) ->
  InflHdSA.obuf_shA Fs p o.
Proof. intros Fs p [l|] X; cbn; [exact (X l eq_refl) | exact I]. Qed.

Lemma orng_ofH : forall RNG (m : mem) p o,
  (forall l, o = Some l -> A_irwStmt.slice_okIA RNG m p (Z.of_nat (length l))) -> InflHdSA.obuf_rngA RNG p o.
Proof.
  intros RNG m p [l|] X; cbn; [| exact I]. intros Hn. unfold zlength in *.
  destruct (X l eq_refl p (Z.of_nat (length l)) ltac:(lia) ltac:(lia) Hn) as (_ & _ & R1 & R2). exact (conj R1 R2).
Qed.

(** the struct's shadow off the scratch ranges, from the struct off the fake region *)
Section ShH.
Context {rc : runConstT}.
Lemma sh_scrH : forall L F H, (H + 80 <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= H) ->
  H mod 8 = 0 -> amem_rng H 80 -> AddrAU.img_hi <= H ->
  ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ) ->
  ABase.al_fake L <= F -> F + 64 <= ABase.al_fake L + AFake_iface.FAKESZ ->
  MemRel.disj_franges (A_infwEntry.fk_scrA L F) (shadow_of H) (Z.of_nat (nshz H 80)).
Proof.
  intros L F H AP H8 AM OI FKA FF FT y Hy Hin.
  assert (AF8 : ABase.al_fake L mod 8 = 0).
  { unfold ABase.al_fake. rewrite Z.mul_comm. replace 4096 with (512 * 8) by reflexivity. rewrite Z.mul_assoc.
    apply Z.mod_mul. discriminate. }
  assert (HY : SHB + (addr! (AddrAU.img_hi / 8)) <= y < HIGHMEM_LO).
  { clear - AM OI H8 Hy. change (2 ^ 47) with 140737488355328 in AM.
    unfold amem_rng, shadow_of, SHB, HIGHMEM_LO, nshz in *. rewrite !Z.shiftr_div_pow2 in * by lia.
    change (2 ^ 3) with 8 in *. rewrite Z2Nat.id in Hy by (Z.div_mod_to_equations; lia).
    Z.div_mod_to_equations. lia. }
  unfold A_infwEntry.fk_scrA in Hin. cbn [MemRel.in_franges] in Hin.
  unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, AFake_iface.FAKESZ in FKA, FT.
  unfold AFake_iface.FAKESZ in Hin.
  destruct Hin as [Hin|[Hin|[Hin|[]]]].
  - unfold SHB, HIGHMEM_LO in HY. clear - HY Hin FKA FF FT. lia.
  - unfold SHB, HIGHMEM_LO in HY. clear - HY Hin FKA FF FT. lia.
  - assert (AF0 : 0 <= ABase.al_fake L) by lia.
    apply (InflHdFrA.shadow_rng_apart H 80 (ABase.al_fake L) AFake_iface.FAKESZ y ltac:(unfold amem_rng in AM; lia) AF0
             ltac:(lia) ltac:(unfold AFake_iface.FAKESZ; lia)); [| exact Hy |].
    + unfold AFake_iface.FAKESZ in *. destruct AP as [A1|A1]; [left | right]; split; assumption.
    + unfold nshz. rewrite !Z.shiftr_div_pow2 by (unfold AFake_iface.FAKESZ; lia). change (2 ^ 3) with 8.
      rewrite Z2Nat.id by (unfold AFake_iface.FAKESZ; Z.div_mod_to_equations; lia).
      unfold AFake_iface.FAKESZ in *. change (11571200 / 8) with (addr! (AFake_iface.FAKESZ / 8)) in Hin.
      replace ((ABase.al_fake L + 11571200 - 1) / 8 - ABase.al_fake L / 8 + 1) with (addr! (AFake_iface.FAKESZ / 8))
        by (clear - AF8 FKA; Z.div_mod_to_equations; lia).
      exact Hin.
Qed.

(** any client range off the fake region has its shadow off the scratch ranges; the fake region's two ends are
    granule-aligned, so the range itself needs no alignment (InflHdSA r2's obuf_shA) *)
Lemma sh_scr_rngH : forall L F p n, (p + n <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= p) ->
  0 <= n -> amem_rng p n -> AddrAU.img_hi <= p ->
  ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ) ->
  ABase.al_fake L <= F -> F + 64 <= ABase.al_fake L + AFake_iface.FAKESZ ->
  MemRel.disj_franges (A_infwEntry.fk_scrA L F) (shadow_of p) (Z.of_nat (nshz p n)).
Proof.
  intros L F p n AP N0 AM OI FKA FF FT y Hy Hin.
  assert (AF8 : ABase.al_fake L mod 8 = 0).
  { unfold ABase.al_fake. rewrite Z.mul_comm. replace 4096 with (512 * 8) by reflexivity. rewrite Z.mul_assoc.
    apply Z.mod_mul. discriminate. }
  unfold A_infwEntry.fk_scrA in Hin. cbn [MemRel.in_franges] in Hin.
  unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS, AFake_iface.FAKESZ in FKA, FT, AP.
  unfold AFake_iface.FAKESZ in Hin. change (11571200 / 8) with (addr! (AFake_iface.FAKESZ / 8)) in Hin.
  change (2 ^ 47) with 140737488355328 in AM.
  unfold amem_rng, shadow_of, SHB, HIGHMEM_LO, nshz in *. rewrite !Z.shiftr_div_pow2 in * by lia.
  change (2 ^ 3) with 8 in *. rewrite Z2Nat.id in Hy by (Z.div_mod_to_equations; lia).
  clear - AP N0 AM OI FKA FF FT Hy Hin AF8. Z.div_mod_to_equations. lia.
Qed.
End ShH.

Section CtxH.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

  (** hctxA at the call constants with the record, from the record's apartness digest *)
  Lemma hctxAH : forall (R0 : bvmap 5 word) (SP pv S inp outp W n ocap WN flush TOT0 F : Z) (L : ABase.alayout)
      (RNG : footprint) (m : mem) HA id H (g : gz_header) hb,
    0 <= H -> HA id = Some H -> A_infwHJRe.hb_ofA HA id g hb ->
    (forall r, In r (ZtRepA.head_rangesA HA (id, g)) -> A_irwStmt.slice_okIA RNG m (fst r) (snd r)) ->
    (forall x, A_infwStmt.hfpA HA id g x ->
       ~ (fa_ofA SP <= x < SP) /\ ~ (F <= x < F + IA_NFR) /\ ~ (fa_ofA SP - IA_CSTK <= x < fa_ofA SP)
       /\ ~ (S <= x < S + 7176) /\ ~ (pv <= x < pv + 112) /\ ~ (inp - 4 <= x < inp - 4 + (n + 4))
       /\ ~ (outp <= x < outp + ocap) /\ ~ (W <= x < W + WN) /\ ~ MemRel.in_franges (A_infwEntry.fk_scrA L F) x
       /\ x + 8 <= fa_ofA SP - IA_CSTK) ->
    ZtRepA.ranges_apartA (ZtRepA.head_rangesA HA (id, g)) -> A_infwStmt.hfitA g ->
    MemRel.disj_franges (A_infwEntry.fk_scrA L F) (shadow_of H) (Z.of_nat (nshz H 80)) ->
    (* r2: every buffer's shadow off the scratch ranges *)
    (forall p (l : list Z), In (p, Z.of_nat (length l)) (ZtRepA.head_rangesA HA (id, g)) ->
       MemRel.disj_franges (A_infwEntry.fk_scrA L F) (shadow_of p) (Z.of_nat (nshz p (Z.of_nat (length l))))) ->
    InflHdSA.hctxA (A_infwHJRe.infw_cvAh R0 SP pv S inp outp W n ocap WN flush TOT0 F L H) RNG hb g.
  Proof.
    intros R0 SP pv S inp outp W n ocap WN flush TOT0 F L RNG m HA id H g [ex nm cm] H0 EH HB SLR FP AA HF DSH DSB.
    pose proof HB as (PX & PN & PC). cbn [InflHdSA.hba_x InflHdSA.hba_n InflHdSA.hba_c] in PX, PN, PC.
    pose proof (rec_inH HA id H g ex nm cm EH PX PN PC) as ER.
    assert (SLb : forall p (l : list Z), In (p, Z.of_nat (length l)) (ZtRepA.head_rangesA HA (id, g)) ->
                  A_irwStmt.slice_okIA RNG m p (Z.of_nat (length l)))
      by (intros p l Hin; exact (SLR _ Hin)).
    pose proof (SLR (H, 80) ltac:(rewrite ER; left; reflexivity)) as SLH. cbn [fst snd] in SLH.
    destruct (SLH H 80 ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & RH & WSH).
    rewrite ER in AA.
    pose proof AA as AA1. rewrite app_assoc in AA1.
    pose proof AA1 as AA2. rewrite app_assoc in AA2.
    destruct HF as (F1 & F2 & F3).
    unfold InflHdSA.hctxA. unfold A_infwHJRe.infw_cvAh.
    cbn [ca_hd ca_sp ca_NF ca_CSP ca_S ca_ZP ca_I0 ca_NI ca_P0 ca_NO ca_WB ca_WN ca_SCR
         InflHdSA.hba_x InflHdSA.hba_n InflHdSA.hba_c].
    split; [intros x Hx; exact (FP x (hfp_hfpAH HA id H g (InflHdSA.HBA ex nm cm) x EH HB Hx))|].
    split.
    { apply sep_ofH. intros l El.
      pose proof (apart_appH _ _ (H, 80) (ex, Z.of_nat (length l)) AA (or_introl eq_refl)
                    ltac:(rewrite in_app_iff; left; rewrite El; exact (or_introl eq_refl))) as X.
      cbn [fst snd] in X. lia. }
    split.
    { apply sep_ofH. intros l El.
      pose proof (apart_appH _ _ (H, 80) (nm, Z.of_nat (length l)) AA (or_introl eq_refl)
                    ltac:(rewrite !in_app_iff; right; left; rewrite El; exact (or_introl eq_refl))) as X.
      cbn [fst snd] in X. lia. }
    split.
    { apply sep_ofH. intros l El.
      pose proof (apart_appH _ _ (H, 80) (cm, Z.of_nat (length l)) AA (or_introl eq_refl)
                    ltac:(rewrite !in_app_iff; right; right; rewrite El; exact (or_introl eq_refl))) as X.
      cbn [fst snd] in X. lia. }
    split; [exact (fit_ofH _ _ F1)|]. split; [exact (fit_ofH _ _ F2)|]. split; [exact (fit_ofH _ _ F3)|].
    split.
    { apply osep_ofH. intros l l' El El'.
      pose proof (apart_appH _ _ (ex, Z.of_nat (length l)) (nm, Z.of_nat (length l')) AA1
                    ltac:(rewrite in_app_iff; right; rewrite El; exact (or_introl eq_refl))
                    ltac:(rewrite in_app_iff; left; rewrite El'; exact (or_introl eq_refl))) as X.
      cbn [fst snd] in X. exact X. }
    split.
    { apply osep_ofH. intros l l' El El'.
      pose proof (apart_appH _ _ (ex, Z.of_nat (length l)) (cm, Z.of_nat (length l')) AA1
                    ltac:(rewrite in_app_iff; right; rewrite El; exact (or_introl eq_refl))
                    ltac:(rewrite in_app_iff; right; rewrite El'; exact (or_introl eq_refl))) as X.
      cbn [fst snd] in X. exact X. }
    split.
    { apply osep_ofH. intros l l' El El'.
      pose proof (apart_appH _ _ (nm, Z.of_nat (length l)) (cm, Z.of_nat (length l')) AA2
                    ltac:(rewrite in_app_iff; right; rewrite El; exact (or_introl eq_refl))
                    ltac:(rewrite El'; exact (or_introl eq_refl))) as X.
      cbn [fst snd] in X. exact X. }
    split; [exact RH|].
    split; [exact (A_ientF.wsr_shF RNG H 80 ltac:(lia) ltac:(lia) WSH)|].
    split.
    { apply (orng_ofH RNG m). intros l El. apply SLb. rewrite ER, !in_app_iff. right. left. rewrite El.
      exact (or_introl eq_refl). }
    split.
    { apply (orng_ofH RNG m). intros l El. apply SLb. rewrite ER, !in_app_iff. right. right. left. rewrite El.
      exact (or_introl eq_refl). }
    split.
    { apply (orng_ofH RNG m). intros l El. apply SLb. rewrite ER, !in_app_iff. right. right. right. rewrite El.
      exact (or_introl eq_refl). }
    split; [exact DSH|].
    split.
    { apply osh_ofH. intros l El. apply DSB. rewrite ER, !in_app_iff. right. left. rewrite El.
      exact (or_introl eq_refl). }
    split.
    { apply osh_ofH. intros l El. apply DSB. rewrite ER, !in_app_iff. right. right. left. rewrite El.
      exact (or_introl eq_refl). }
    apply osh_ofH. intros l El. apply DSB. rewrite ER, !in_app_iff. right. right. right. rewrite El.
    exact (or_introl eq_refl).
  Qed.
End CtxH.
