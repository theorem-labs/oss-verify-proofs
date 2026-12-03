(*           (                )             WHOLE RETARGET to the r2 ASan pin (api r2         , ASan         , lps
           ) of 11-15         D17b/D6A/DKitDA.v, from           's relabel e9 text; names kept (   (c)).
   Hand changes: FRisD / FRiD state the image range and its shadow by name, as r2's DeflKitF6a.DKF (dkf_imgsh /
   dkf_open's first conjunct) does, in place of the 11-15 decimal literal pairs (the 11-15 image's shadow start and
   length; the 11-15 image's start and length). DRAFT: not built (its D6A imports are not yet placed). *)
(* reloc14 146da4a356b615afe8012f60827d6991 *)
(* unit-d            (ASan deflate() G2, for every deflate() stage walk): the kit lemmas for a walk inside deflate()'s
   336-byte frame (zlib 1.4; 1.3.1: 352) on the dsl ASan image, in D6A/DeflStgA's Section shape (FR = DEFL_FR6a, K a variable).        's
   DStA6a_1 lemmas for deflate_stored's frame, restated for deflate():
   - [FR*]: the footprint facts as a walk's accesses meet them (DeflKitF6a.DKF opened, the shadow in division form);
   - [AF_wbytes_topD], [DI_st_topD]: AF6a and DeflKit6a.DI across a store into deflate()'s own frame (DI on both
     memories: the frame is outside DI's write set);
   - [cell_wo_offD], [cell_wo_off0D]: a frame cell across a frame store at another offset;
   - [heap_keepA]: the heap across a run confined to deflate()'s write regions, the form every stage takes as a Section
     hypothesis (discharged once, from FrameHeapA.aheap_frame_a and the call's client facts). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import DS6 DeflSlow6_1_free DeflSlow6_2_free.   (*            CalleeKits6_free dropped (no name cited;              no api-driver text imports S6Adler*;                  ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a DS6a DKBase6a TreesRod6a TreesApi6a TrApi6a
  DeflBlkApi6a DeflKit6a ShadowE1 ShadowSym Callee6a CalleeF6a CalleeFk6a DeflKitA6a TrSmallApiF6a DeflKitF6a DeflStgA
  DeflFinA DeflApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(** the heap across a run confined to the regions F (the shape each stage's Section takes) *)
Definition heap_keepA
    (AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop)
    (L : ABase.alayout) (RNG : footprint) (st : AsanCtrl.astate) (LB : list ABase.ablock) (F : franges) : Prop :=
  forall m m', AHEAPa L RNG st LB m -> agree_out F m m' -> (forall x, m x <> None -> m' x <> None) ->
    AHEAPa L RNG st LB m'.

(** frame cells: the offsets from the frame base decide apartness by computation *)
Lemma cell_wo_offD : forall M (B c1 c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 336) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 336)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 336 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw (B + c1)) bs) (B + c2) w2 v.
Proof.
  intros M B c1 c2 w2 bs v Hc Hb HB0 HB1.
  apply andb_prop in Hb as [Hb H5]. apply andb_prop in Hb as [Hb H4]. apply andb_prop in Hb as [Hb H3].
  apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1, H2, H3, H4.
  apply cell_write_other; [exact Hc | lia | lia | lia | lia |].
  apply Bool.orb_true_iff in H5. destruct H5 as [H5|H5]; apply Z.leb_le in H5; lia.
Qed.

Lemma cell_wo_off0D : forall M (B c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((Z.of_nat (length bs) <=? 336) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 336)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 336 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw B) bs) (B + c2) w2 v.
Proof.
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_offD; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.

Lemma cell_write_same_eqD : forall M a b (w : nat) v v',
  b = a -> v' = v -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> cell s6a_segs (wbytes M (zw b) (Z_to_le_bytes w v')) a w v.
Proof. intros M a b w v v' -> -> Ha Hw. apply cell_write_same; assumption. Qed.

Lemma wbytes_localD : forall bs (m m' : word -> option byte) (a x : word),
  m x = m' x -> wbytes m a bs x = wbytes m' a bs x.
Proof.
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.

(* the state's gzhead (S + 56) and gzindex (S + 64) cells: dsl_layout fields 7 and 8 (DS6a names no lemma for them) *)
Lemma ds6a_gzheadD : forall m S p X, ds6a_scalars m S p X -> cell s6a_segs m (S + 56) 8 (ds_gzhead X).
Proof. intros m S p X H. exact (fields_nth s6a_segs m S _ _ 7 56 8%nat _ H eq_refl eq_refl). Qed.
Lemma ds6a_gzindexD : forall m S p X, ds6a_scalars m S p X -> cell s6a_segs m (S + 64) 8 (ds_gzindex X).
Proof. intros m S p X H. exact (fields_nth s6a_segs m S _ _ 8 64 8%nat _ H eq_refl eq_refl). Qed.

(* a range ending on a granule boundary: shz (last byte r) is shz0 *)
Lemma shz_shz0D : forall segs m P len, (P + len) mod 8 = 0 -> 0 <= P -> 0 < len -> shz segs m P len -> shz0 segs m P len.
Proof.
  intros segs m P len H8 HP Hl (r & Hr & Hu). unfold shz0. unfold shz_bytes in Hu.
  destruct Hr as [->|(Hr1 & Hr2)].
  - pose proof (nshz_pos P len HP Hl) as Hn.
    replace (nshz P len) with (Datatypes.S (Nat.pred (nshz P len))) by lia.
    rewrite <- repeat_cons in Hu. cbn [repeat]. exact Hu.
  - exfalso. assert ((P + len - 1) mod 8 = 7) by (Z.div_mod_to_equations; lia). lia.
Qed.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint) (K : Z).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Local Abbreviation strm := (p_strm p).
Local Abbreviation FR := DEFL_FR6a.
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K FR.
Hypothesis HF : DKF RNG K S sp p zp ds.
Let HH : DKH ROM mem S p zp ds flush ra sp K FR := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (AF6a S p zp ds sp K FR).
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

(** * The footprint facts *)
Lemma FRfD : rng RNG (sp - K) K.
Proof. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRisD : rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo).
Proof. exact (dkf_imgsh _ _ _ _ _ _ _ HF). Qed.
Lemma FRiD : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo).
Proof. exact (proj1 (dkf_open _ _ _ _ _ _ _ HF)). Qed.
Lemma FRsD : rng RNG S 5968.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & H & _). exact H. Qed.
Lemma FRpD : rng RNG PB PBL.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRzD : rng RNG strm 112.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRsdD : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _). unfold ds6_SIZE in HS.
  exact (wsr_divK RNG S 5968 ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRpdD : rng RNG (PB / 2 ^ 3 + 2147450880) ((PB + PBL - 1) / 2 ^ 3 - PB / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & HP & _).
  pose proof (wf_lbs _ HWF) as Wlbs.
  exact (wsr_divK RNG PB PBL ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRzdD : rng RNG (strm / 2 ^ 3 + 2147450880) ((strm + 112 - 1) / 2 ^ 3 - strm / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & _ & Hz & _). unfold zsl_SIZE in Hz.
  exact (wsr_divK RNG strm 112 ltac:(lia) ltac:(lia) H).
Qed.

(** * AF and DI across a store into deflate()'s own frame [sp - FR, sp) *)
Lemma AF_wbytes_topD : forall (m : word -> option byte) (b : Z) bs,
  AF m -> sp - FR <= b -> b + Z.of_nat (length bs) <= sp -> AF (wbytes m (zw b) bs).
Proof.
  intros m b bs HAF Hb0 Hb1. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold HIGHMEM_LO in HHI.
  apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA [(b, Z.of_nat (length bs))] m); [exact HAF | | | ].
  - apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia].
  - intros x [Hx|[]]. cbn in Hx. unfold SHB, HIGHMEM_LO. lia.
  - intros x [Hx|[]] Hi. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi].
    unfold ZRF. cbn [in_franges]. left. lia.
Qed.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE in H.

Lemma DI_st_topD : forall m1 m X (a : Z) bs,
  DI m1 m X -> sp - FR <= a -> a + Z.of_nat (length bs) <= sp -> DI (wbytes m1 (zw a) bs) (wbytes m (zw a) bs) X.
Proof.
  intros m1 m X a bs (HB & HR & HS3) Ha0 Ha1.
  pose proof (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) as HRL.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  unfold FR, DEFL_FR6a in *.
  split; [apply (BR_st_frame _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB | unfold DEFL_FR6a; lia | lia]|].
  split; [| exact HS3]. unfold RZ.
  split; [apartF 0%nat 2%nat A; apply cells_write_other; try lia; exact Cw|].
  split; [apartF 0%nat 3%nat A; apply cells_write_other; try lia; exact Cp|].
  split; [apartF 0%nat 4%nat A; apply cells_write_other; try lia; exact Ch|].
  split; [apartF 0%nat 6%nat A; apply zsl_scalars_frame; unfold zsl_SIZE; try lia; exact Zs|].
  split; [apartF 0%nat 8%nat A; unfold zsl_input in *; rewrite Ein in *; apply cells_write_other; try lia; exact Zi|].
  split; [apartF 0%nat 7%nat A; unfold zsl_outA6a in *; apply cells_write_other; try lia; exact Zo|].
  split; [| exact HC].
  unfold RZmisc.
  split; [apply (trees_rod_clear_wr R6a _ _ HRC); (apply wr_ok_wbytes; [apply wr_ok_refl | intros x Hx; apply MF; lia | lia | lia])|].
  split.
  { refine (rom_agree6a ROM [(a, Z.of_nat (length bs))] m _ HRL HRD _ _).
    - apply agree_out_wbytes; try lia; [apply agree_out_refl | apply sub_franges_here; lia].
    - intros x Hx. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x). unfold ZRF. cbn [in_franges]. lia. }
  split; [intros x Hx; apply wbytes_localD; exact (HAG x Hx)|]. split; [apply mapped_wbytes; exact MF|].
  intros x Hx. apply wbytes_grows. exact (HGR x Hx).
Qed.

(** * The run's write set: between two DI facts whose reference memories differ only inside Fx, everything changed
    lies in the call's regions (ZRF) or in Fx (the heap's and AF's frame arguments take this) *)
Lemma agree_ZRF_DI2 : forall (Fx : franges) m1 m1' m M X Y,
  DI m1 m X -> DI m1' M Y -> agree_out Fx m1 m1' ->
  agree_out (ZRF K S sp p zp ds ++ Fx) m M.
Proof.
  intros Fx m1 m1' m M X Y (_ & HR1 & _) (_ & HR2 & _) Hag.
  pose proof HR1 as (_ & _ & _ & _ & _ & _ & (_ & _ & HAG1 & _ & _) & HC1).
  pose proof HR2 as (_ & _ & _ & _ & _ & _ & (_ & _ & HAG2 & _ & _) & HC2).
  pose proof HC1 as (_ & _ & _ & _ & Eo1 & Hao1 & _). pose proof HC2 as (_ & _ & _ & _ & Eo2 & Hao2 & _).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  assert (W1 : forall x, in_franges (GDo S p zp ds sp K FR (ds_strm X)) x -> in_franges (ZRF K S sp p zp ds ++ Fx) x).
  { intros x Hx. apply in_franges_appA. left. unfold GDo, ZRF, ds6_SIZE, zsl_SIZE, FR, DEFL_FR6a in *.
    cbn [in_franges] in Hx |- *. lia. }
  assert (W2 : forall x, in_franges (GDo S p zp ds sp K FR (ds_strm Y)) x -> in_franges (ZRF K S sp p zp ds ++ Fx) x).
  { intros x Hx. apply in_franges_appA. left. unfold GDo, ZRF, ds6_SIZE, zsl_SIZE, FR, DEFL_FR6a in *.
    cbn [in_franges] in Hx |- *. lia. }
  assert (W3 : forall x, in_franges Fx x -> in_franges (ZRF K S sp p zp ds ++ Fx) x).
  { intros x Hx. apply in_franges_appA. right. exact Hx. }
  intros x Hx.
  rewrite (HAG2 x ltac:(intro H; apply Hx; apply W2; exact H)).
  rewrite (Hag x ltac:(intro H; apply Hx; apply W3; exact H)).
  symmetry. exact (HAG1 x ltac:(intro H; apply Hx; apply W1; exact H)).
Qed.

(** * The heap from DI: every memory DI relates agrees with mem outside ZRF and keeps mem's cells (BR), so a stage
    with no fake frame gets the heap at its exit from the heap at deflate()'s entry, whatever its calls did *)
Lemma DI_heapD
    (AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop)
    (L : ABase.alayout) (st : AsanCtrl.astate) (LB : list ABase.ablock) :
  (forall m', agree_out (ZRF K S sp p zp ds) mem m' -> (forall x, mem x <> None -> m' x <> None) ->
     AHEAPa L RNG st LB m') ->
  forall m1 m X, DI m1 m X -> AHEAPa L RNG st LB m.
Proof.
  intros HKM m1 m X (HB & _ & _).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & Hag & _ & _ & Hg).
  exact (HKM m Hag Hg).
Qed.

(** * The frame cells (saved registers, spills, &s->gzhead) across a store outside the window under and in deflate()'s
    frame *)
Lemma frame_keepD : forall m (b : Z) bs (regs0 : bvmap 5 word),
  0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 -> (b + Z.of_nat (length bs) <= sp - K \/ sp <= b) ->
  FRMSD sp m regs0 -> SPLD S p flush sp m -> SPLD176 S sp m ->
  FRMSD sp (wbytes m (zw b) bs) regs0 /\ SPLD S p flush sp (wbytes m (zw b) bs) /\ SPLD176 S sp (wbytes m (zw b) bs).
Proof.
  intros m b bs regs0 Hb0 Hb1 Hd H1 H2 H3.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold HIGHMEM_LO, DEFL_FR6a in *. unfold FRMSD, SPLD, SPLD176, DEFL_FR6a in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat split; (apply cell_write_other; [assumption | lia | cbn; lia | lia | lia | cbn; lia]).
Qed.

(* the frame cells between two memories DI relates to the same m1 (a callee's run: DI's write set GDo misses the frame
   [SP, sp)) *)
Lemma frame_DI2D : forall m1 m m' X X' (regs0 : bvmap 5 word),
  DI m1 m X -> DI m1 m' X' ->
  FRMSD sp m regs0 /\ SPLD S p flush sp m /\ SPLD176 S sp m ->
  FRMSD sp m' regs0 /\ SPLD S p flush sp m' /\ SPLD176 S sp m'.
Proof.
  intros m1 m m' X X' regs0 (_ & HR1 & _) (_ & HR2 & _) H3.
  pose proof HR1 as (_ & _ & _ & _ & _ & _ & (_ & _ & HAG1 & _ & _) & HC1).
  pose proof HR2 as (_ & _ & _ & _ & _ & _ & (_ & _ & HAG2 & _ & _) & HC2).
  pose proof HC1 as (_ & _ & _ & _ & Eo1 & Hao1 & _). pose proof HC2 as (_ & _ & _ & _ & Eo2 & Hao2 & _).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold HIGHMEM_LO, DEFL_FR6a in *.
  set (F := GDo S p zp ds sp K FR (ds_strm X) ++ GDo S p zp ds sp K FR (ds_strm X')).
  assert (Hag : agree_out F m m').
  { intros x Hx. unfold F in Hx.
    pose proof (HAG1 x ltac:(intro H; apply Hx; apply in_franges_appA; left; exact H)) as E1.
    pose proof (HAG2 x ltac:(intro H; apply Hx; apply in_franges_appA; right; exact H)) as E2. congruence. }
  assert (Hd : forall a (w : nat), sp - 336 <= a -> a + Z.of_nat w <= sp -> disj_franges F a (Z.of_nat w)).
  { intros a w H1 H2 x Hx Hin. unfold F in Hin. apply in_franges_appA in Hin.
    destruct Hin as [Hin|Hin];
      [apply (out_GDo _ _ _ _ _ _ _ _ _ _ _ HH (ds_strm X) x Hin ltac:(lia))
      | apply (out_GDo _ _ _ _ _ _ _ _ _ _ _ HH (ds_strm X') x Hin ltac:(lia))]; unfold FR, DEFL_FR6a; lia. }
  unfold FRMSD, SPLD, SPLD176, DEFL_FR6a in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat split; (eapply cell_agree_out; [exact Hag | apply Hd; cbn; lia | lia | cbn; lia | assumption]).
Qed.

(* the same with the three as one conjunction (so a chain of stores is one apply per store) *)
Lemma frame_keep3D : forall m (b : Z) bs (regs0 : bvmap 5 word),
  0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 -> (b + Z.of_nat (length bs) <= sp - K \/ sp <= b) ->
  FRMSD sp m regs0 /\ SPLD S p flush sp m /\ SPLD176 S sp m ->
  FRMSD sp (wbytes m (zw b) bs) regs0 /\ SPLD S p flush sp (wbytes m (zw b) bs) /\ SPLD176 S sp (wbytes m (zw b) bs).
Proof. intros m b bs regs0 Hb0 Hb1 Hd (H1 & H2 & H3). apply frame_keepD; assumption. Qed.

(*         1.4: SPLD144 (strm + 24 at SP + 144) across the same stores and callee runs *)
Lemma frame144_keepD : forall m (b : Z) bs,
  0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 -> (b + Z.of_nat (length bs) <= sp - K \/ sp <= b) ->
  SPLD144 p sp m -> SPLD144 p sp (wbytes m (zw b) bs).
Proof.
  intros m b bs Hb0 Hb1 Hd H1.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold HIGHMEM_LO, DEFL_FR6a in *. unfold SPLD144, DEFL_FR6a in *.
  apply cell_write_other; [assumption | lia | cbn; lia | lia | lia | cbn; lia].
Qed.

Lemma frame144_DI2D : forall m1 m m' X X', DI m1 m X -> DI m1 m' X' -> SPLD144 p sp m -> SPLD144 p sp m'.
Proof.
  intros m1 m m' X X' (_ & HR1 & _) (_ & HR2 & _) H3.
  pose proof HR1 as (_ & _ & _ & _ & _ & _ & (_ & _ & HAG1 & _ & _) & HC1).
  pose proof HR2 as (_ & _ & _ & _ & _ & _ & (_ & _ & HAG2 & _ & _) & HC2).
  pose proof HC1 as (_ & _ & _ & _ & Eo1 & Hao1 & _). pose proof HC2 as (_ & _ & _ & _ & Eo2 & Hao2 & _).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold HIGHMEM_LO, DEFL_FR6a in *.
  set (F := GDo S p zp ds sp K FR (ds_strm X) ++ GDo S p zp ds sp K FR (ds_strm X')).
  assert (Hag : agree_out F m m').
  { intros x Hx. unfold F in Hx.
    pose proof (HAG1 x ltac:(intro H; apply Hx; apply in_franges_appA; left; exact H)) as E1.
    pose proof (HAG2 x ltac:(intro H; apply Hx; apply in_franges_appA; right; exact H)) as E2. congruence. }
  assert (Hd : forall a (w : nat), sp - 336 <= a -> a + Z.of_nat w <= sp -> disj_franges F a (Z.of_nat w)).
  { intros a w H1 H2 x Hx Hin. unfold F in Hin. apply in_franges_appA in Hin.
    destruct Hin as [Hin|Hin];
      [apply (out_GDo _ _ _ _ _ _ _ _ _ _ _ HH (ds_strm X) x Hin ltac:(lia))
      | apply (out_GDo _ _ _ _ _ _ _ _ _ _ _ HH (ds_strm X') x Hin ltac:(lia))]; unfold FR, DEFL_FR6a; lia. }
  unfold SPLD144, DEFL_FR6a in *.
  eapply cell_agree_out; [exact Hag | apply Hd; cbn; lia | lia | cbn; lia | assumption].
Qed.

(** * Facts of deflate()'s entry memory outside its write regions, at a stage memory (DI's BR half: agree_out Fd mem m):
    the gzip record's cells and their shadow *)
Lemma disj_zrf_of_gzxD : forall L a n,
  disj_franges (gzx_regionsA S p zp ds sp K L) a n -> disj_franges (ZRF K S sp p zp ds) a n.
Proof.
  intros L a n H x Hx Hin. apply (H x Hx). unfold gzx_regionsA. apply in_franges_appA. left.
  unfold ZRF, ds6_SIZE, ds6a_SIZE in *. cbn [in_franges] in Hin |- *. exact Hin.
Qed.

Lemma cell_mD : forall m1 m X a (w : nat) v,
  DI m1 m X -> disj_franges (ZRF K S sp p zp ds) a (Z.of_nat w) -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 ->
  cell s6a_segs mem a w v -> cell s6a_segs m a w v.
Proof.
  intros m1 m X a w v (HB & _ & _) Hd Ha Haw Hc.
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & Hag & _ & _ & _).
  exact (cell_agree_out _ _ _ _ _ _ _ Hag Hd Ha Haw Hc).
Qed.

Lemma shz_mD : forall m1 m X P n,
  DI m1 m X -> 0 <= P -> 0 < n -> P + n <= 2 ^ 47 -> shz s6a_segs mem P n -> shz s6a_segs m P n.
Proof.
  intros m1 m X P n (HB & _ & _) HP Hn HPn Hz.
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (_ & _ & _ & _ & Hag & _ & _ & _).
  pose proof (DeflKitA6a.regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
  apply (shz_agree _ _ _ _ _ _ HP Hn Hag); [|exact Hz].
  apply DeflKitA6a.nogap_apart_shadow; [| lia | lia | lia].
  intros x Hx. unfold DeflKit6a.Fd, ZRF in Hx. cbn [in_franges] in Hx.
  unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE, zsl_SIZE in *.
  destruct Hx as [Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[Hx|[]]]]]]]]];
    [clear - Hx A0 | clear - Hx A1 | clear - Hx A2 | clear - Hx A3 | clear - Hx A4 | clear - Hx A5
    | clear - Hx A6 | clear - Hx A7]; lia.
Qed.

(** * AF6a across a store into deflate()'s write regions (the state, the pending buffer, the stream): application
    memory, outside the image *)
Lemma AF_wbytes_ZD : forall (m : word -> option byte) (b : Z) bs,
  AF m -> 0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 ->
  (forall x, b <= x < b + Z.of_nat (length bs) -> in_franges (ZRF K S sp p zp ds) x) ->
  AF (wbytes m (zw b) bs).
Proof.
  intros m b bs HAF Hb0 Hb1 HZ.
  pose proof (DeflKitA6a.regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
  apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA [(b, Z.of_nat (length bs))] m); [exact HAF | | | ].
  - apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia].
  - intros x [Hx|[]]. cbn in Hx. specialize (HZ x ltac:(lia)). unfold ZRF in HZ. cbn [in_franges] in HZ.
    unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE, zsl_SIZE in *.
    destruct HZ as [Hx'|[Hx'|[Hx'|[Hx'|[Hx'|[Hx'|[Hx'|[Hx'|[]]]]]]]]];
      [clear - Hx' A0 | clear - Hx' A1 | clear - Hx' A2 | clear - Hx' A3 | clear - Hx' A4 | clear - Hx' A5
      | clear - Hx' A6 | clear - Hx' A7]; lia.
  - intros x [Hx|[]] Hi. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x); [apply HZ; lia | exact Hi].
Qed.

(** * The scalar stores the stages make (       's DflA6a_1 statements, restated here so the G2 walks do not wait on
    that file; a later switch of import is mechanical): status (S + 8), last_flush (S + 76), the stream's adler
    (strm + 96), and an inline put_byte (U: Defl6w_4.DI_put_byte) *)
Local Abbreviation BRm := (BR s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc
                              (DeflKit6a.Fd S p zp ds sp K) mem S p PBL).
Local Ltac other9D A := apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact A.
Local Ltac scalar_headD UPD :=
  intros m s v HB; pose proof HB as (A & B & C & D & E & G & H & I & J);
  pose proof (BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (HS & HPB & Hdisj & _); unfold BitsLib.BR, ds6_SIZE, dsl_SIZE in *;
  split; [apply UPD; unfold ds6_SIZE, dsl_SIZE; try lia; exact A|];
  split; [unfold ds6a_arrays in *; apply arrays_write_gap; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; try (cbn; lia); exact B|];
  split; [exact C|];
  split; [dsred; other9D D|];
  split; [dsred; exact E|];
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia);
          [exact G | intros x Hx; apply (HFS_d S p zp ds sp K); cbn in Hx; unfold ds6_SIZE, dsl_SIZE; lia]|];
  split; [apply mapped_wbytes; exact H|]; split; [apply mapped_wbytes; exact I|];
  intros x Hx; apply wbytes_grows; exact (J x Hx).

Lemma BR_st_statusD : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 8)) (Z_to_le_bytes 4 v)) (set_status s v).
Proof. scalar_headD (dsl_upd_status s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc). Qed.
Lemma BR_st_last_flushD : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 76)) (Z_to_le_bytes 4 v)) (set_last_flush s v).
Proof. scalar_headD (dsl_upd_last_flush s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc). Qed.

Local Ltac di_scalarD BRL :=
  intros m1 m X v a HDI Ea; subst a; destruct HDI as (HB & HR & HS3); split;
  [ apply BRL; exact HB
  | split; [ dsred; eapply (RZ_st_S _ _ _ _ _ _ _ _ _ _ _ HH); [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia]
           | dsred; exact HS3 ] ].

Lemma DI_st_statusD : forall m1 m X v a, DI m1 m X -> a = S + 8 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_status X v).
Proof. di_scalarD BR_st_statusD. Qed.
Lemma DI_st_last_flushD : forall m1 m X v a, DI m1 m X -> a = S + 76 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_last_flush X v).
Proof. di_scalarD BR_st_last_flushD. Qed.

Lemma cset_adler_ioD : forall st v,
  cs_input (cset_adler st v) = cs_input st /\ cs_out_rev (cset_adler st v) = cs_out_rev st /\ cs_avail_out (cset_adler st v) = cs_avail_out st.
Proof. intros st v. destruct st; repeat split; reflexivity. Qed.

Lemma DI_st_adlerD : forall m1 m X v a, DI m1 m X -> a = strm + 96 -> 0 <= v < 2 ^ 64 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_strm X (cset_adler (ds_strm X) v)).
Proof.
  intros m1 m X v a HDI -> Hv. pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & _ & _ & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (cset_adler_ioD (ds_strm X) v) as (E1 & E2 & E3).
  apply (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | | exact E1 | exact E2 | rewrite E2, E3; exact Eout | rewrite E3; exact Hao | lia | cbn; lia].
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS0 & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply (zsl_upd_adler s6a_segs m strm zp S (ds_strm X) v Zs); [lia | unfold zsl_SIZE; lia].
Qed.

(* one inline put_byte: pending := pending + 1, then pending_buf[pending] := c *)
Lemma DI_put_byteD : forall m1 m X v a1 a2 c c',
  DI m1 m X -> a1 = S + 40 -> v = ds_pending X + 1 -> a2 = PB + ds_pending X -> 0 <= ds_pending X < PBL ->
  c' mod 2 ^ 8 = c mod 2 ^ 8 ->
  DI m1 (wbytes (wbytes m (zw a1) (Z_to_le_bytes 8 v)) (zw a2) (Z_to_le_bytes 1 c)) (put_byte X c').
Proof.
  intros m1 m X v a1 a2 c c' HDI Ha1 Hv Ha2 Hp Hc. subst v.
  pose proof (DI_st_pending _ _ _ _ _ _ _ _ _ _ _ HH m1 m X (ds_pending X + 1) a1 HDI Ha1) as H1.
  pose proof (DI_st_pb _ _ _ _ _ _ _ _ _ _ _ HH m1 _ (set_pending X (ds_pending X + 1)) a2 (ds_pending X) c c' H1 Ha2 Hp Hc)
    as H2.
  eapply DI_eqst; [exact H2|]. unfold put_byte. destruct X. reflexivity.
Qed.

End Walk.
End FXG.
