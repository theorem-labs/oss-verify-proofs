(*         (ZD2_P, deflateSetDictionary,           ): srep_at across deflateSetDictionary's own stores before the
   first fill_window on the P image (ZdSetDictRawP's sd_pre1w / sd_pre0 .. sd_setup): wrap = 0; strstart = block_start
   = insert = 0 after CLEAR_HASH; the two input cursors. The P twin of                    (ZdRepP's srep_at). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate DeflateApi2 DeflateLz Trees TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdRawU ZdModelU.   (* image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import ZdRepP ZdFrameP ZdSmallP ZdUpdP ZdCellsP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmt2DP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdReset2P.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     speed (             ,                 step 1): no zify_cheap_cleanup pass in lia *)

(*               (G08 speed,     ; proofs only, every statement unchanged; the method of my ZdInitRsP         , helper names
   suffixed _sd): the four 60-field splits by fields_upd_all_sd (one cbn for the 60 per-field implications) and the write
   set's GAPS (one disjointness fact per gap, one closed boolean per field) *)
Lemma dfrom_sub_sd : forall W a n a' n', disjoint_from W a n -> a <= a' -> a' + n' <= a + n -> disjoint_from W a' n'.
Proof.
  induction W as [|[lo hi] W IH]; cbn [disjoint_from]; intros a n a' n' D H1 H2; [exact I|].
  destruct D as [D1 D2]. split; [lia| exact (IH _ _ _ _ D2 H1 H2)].
Qed.
Lemma cell_munch_gap_sd : forall W (m m' : mem) S g1 g2 o w v,
  munch W m m' -> disjoint_from W (S + g1) (g2 - g1) -> 0 <= S -> S + 5968 <= 2^64 ->
  ((0 <=? g1) && (g2 <=? 5968) && (g1 <=? o) && (o + Z.of_nat w <=? g2))%bool = true ->
  MemRel.cell psegs m (S + o) w v -> MemRel.cell psegs m' (S + o) w v.
Proof.
  intros W m m' S g1 g2 o w v MU D SG0 SGH B C.
  rewrite !Bool.andb_true_iff, !Z.leb_le in B. destruct B as (((B1 & B2) & B3) & B4).
  eapply cell_munch; [exact C | exact MU | lia | lia |]. eapply dfrom_sub_sd; [exact D | lia | lia].
Qed.
Fixpoint fupd_all_sd (m m' : mem) (A : Z) (L : list (Z * nat)) (vs vs' : list Z) : Prop :=
  match L, vs, vs' with
  | [], [], [] => True
  | (o, w) :: L', v :: vs1, v' :: vs1' =>
      (MemRel.cell psegs m (A + o) w v -> MemRel.cell psegs m' (A + o) w v') /\ fupd_all_sd m m' A L' vs1 vs1'
  | _, _, _ => False
  end.
Lemma fields_upd_all_sd : forall (m m' : mem) A L vs vs',
  MemRel.fields psegs m A L vs -> fupd_all_sd m m' A L vs vs' -> MemRel.fields psegs m' A L vs'.
Proof.
  intros m m' A L. induction L as [|[o w] L IH]; intros [|v vs] [|v' vs'] HF HU;
    cbn [MemRel.fields fupd_all_sd] in HF, HU |- *; try contradiction; try exact I.
  destruct HF as (C & HF). destruct HU as (U & HU). split; [exact (U C)| exact (IH vs vs' HF HU)].
Qed.
Local Ltac gapd MU Sv g1 g2 prover :=
  lazymatch type of MU with munch ?W _ _ =>
    let G := fresh "GAP" in assert (G : disjoint_from W (Sv + g1) (g2 - g1)) by prover end.
Local Ltac gap_cell MU SG0 SGH C :=
  match goal with G : disjoint_from _ (_ + ?g1) (?g2 - _) |- _ =>
    apply (cell_munch_gap_sd _ _ _ _ g1 g2 _ _ _ MU G SG0 SGH); [reflexivity | exact C] end.

(* every lia below runs on a cleared context: with srep's fifteen apartness disjunctions in scope, lia splits them all *)

(** wrap = 0: + 0x104 *)
Lemma srep_set_wrap0 : forall (m m' : mem) L HA pv z X S p gh,
  srep_at m L HA pv z X S p gh -> munch [(S + 48, S + 52)] m m' -> wmono psegs m m' ->
  rw_cells psegs m' (S + AddrP.o_deflate_state__wrap) [C4 (Z_to_bv 64 0)] ->
  srep_at m' L HA pv z (set_wrap X 0) S p gh.
Proof.
  intros m m' L HA pv z X S p gh SAt MU WM HWR.
  pose proof SAt as SAt0.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof (dsk_apart_all pv S p X APt) as AP. cbv zeta in AP.
  destruct AP as (A_zs & _ & _ & _ & _ & A_sw & A_sp & A_sh & A_sb & _ & _ & _ & _ & _ & _).
  pose proof DIv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IB0 & BU0 & _).
  unfold DS6p.ds6p_SIZE in *.
  eapply (srep_at_upd m m' L HA pv z z X (set_wrap X 0) S p gh _ SAt0 MU WM).
  - cbn [disjoint_from]. split; [clear - A_sw; lia | exact I].
  - cbn [disjoint_from]. split; [clear - A_sp; lia | exact I].
  - cbn [disjoint_from]. split; [clear - A_sh; lia | exact I].
  - eapply zsrep_munch; [exact ZS | exact MU | exact WM | cbn [disjoint_from]; split; [clear - A_zs; lia | exact I]].
  - (*                the write set leaves the struct's gaps [0,48) [52,5968) *)
    assert (SG0 : 0 <= S) by (clear - S0; lia). assert (SGH : S + 5968 <= 2^64) by (clear - SH; lia).
    gapd MU S 0 48 ltac:(cbn [disjoint_from]; clear - S0; repeat split; lia).
    gapd MU S 52 5968 ltac:(cbn [disjoint_from]; clear - S0; repeat split; lia).
    eapply fields_upd_all_sd; [exact SC |].
    cbn -[MemRel.cell psegs]. repeat match goal with |- _ /\ _ => split end.
    all: first [ exact I | intros C; first [ gap_cell MU SG0 SGH C | apply rw_C4_cell; exact HWR ] ].
  - eapply ds6u_arrays_munch; [exact AR | exact MU | cbn [disjoint_from]; split; [clear - S0 SH; lia | exact I]
                              | clear - S0 SH; lia | clear - S0 SH; lia].
  - unfold DS6p.ds6p_pendA in *; cbn [set_wrap ds_pending_buf].
    eapply arr_munch; [exact PB | exact MU | rewrite Z.mul_1_l; cbn [disjoint_from]; split; [clear - A_sb; lia | exact I]
                      | clear - IB0; lia | right; clear - IB0 BU0; lia | reflexivity].
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact TL.
  - unfold dsk_ranges in *. destruct RG as (R1 & R2 & R3 & R4 & R5).
    split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [cbn [ds_wrap set_wrap]; clear; lia | exact R5].
  - exact DZ.
  - exact DB8.
  - unfold dsk_inv in *. split; [cbn [ds_wrap set_wrap]; clear; lia | exact (proj2 DIv)].
Qed.

(** strstart = block_start = insert = 0 (after CLEAR_HASH): + 0x18c .. + 0x194 *)
Lemma srep_set_szero : forall (m m' : mem) L HA pv z X S p gh,
  srep_at m L HA pv z X S p gh ->
  munch [(S + 152, S + 160); (S + 172, S + 176); (S + 5932, S + 5936)] m m' -> wmono psegs m m' ->
  rw_cells psegs m' (S + AddrP.o_deflate_state__insert) [C4 (Z_to_bv 64 0)] ->
  rw_cells psegs m' (S + AddrP.o_deflate_state__block_start) [C8 (Z_to_bv 64 0)] ->
  rw_cells psegs m' (S + AddrP.o_deflate_state__strstart) [C4 (Z_to_bv 64 0)] ->
  srep_at m' L HA pv z (set_insert (set_block_start (set_strstart X 0) 0) 0) S p gh.
Proof.
  intros m m' L HA pv z X S p gh SAt MU WM HI HB HS.
  pose proof SAt as SAt0.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof (dsk_apart_all pv S p X APt) as AP. cbv zeta in AP.
  destruct AP as (A_zs & _ & _ & _ & _ & A_sw & A_sp & A_sh & A_sb & _ & _ & _ & _ & _ & _).
  pose proof DIv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IB0 & BU0 & _).
  unfold DS6p.ds6p_SIZE in *.
  eapply (srep_at_upd m m' L HA pv z z X (set_insert (set_block_start (set_strstart X 0) 0) 0) S p gh _ SAt0 MU WM).
  - cbn [disjoint_from]. repeat split; clear - A_sw; lia.
  - cbn [disjoint_from]. repeat split; clear - A_sp; lia.
  - cbn [disjoint_from]. repeat split; clear - A_sh; lia.
  - eapply zsrep_munch; [exact ZS | exact MU | exact WM | cbn [disjoint_from]; repeat split; clear - A_zs; lia].
  - (*                the write set leaves the struct's gaps [0,152) [160,172) [176,5932) [5936,5968) *)
    assert (SG0 : 0 <= S) by (clear - S0; lia). assert (SGH : S + 5968 <= 2^64) by (clear - SH; lia).
    gapd MU S 0 152 ltac:(cbn [disjoint_from]; clear - S0; repeat split; lia).
    gapd MU S 160 172 ltac:(cbn [disjoint_from]; clear - S0; repeat split; lia).
    gapd MU S 176 5932 ltac:(cbn [disjoint_from]; clear - S0; repeat split; lia).
    gapd MU S 5936 5968 ltac:(cbn [disjoint_from]; clear - S0; repeat split; lia).
    eapply fields_upd_all_sd; [exact SC |].
    cbn -[MemRel.cell psegs]. repeat match goal with |- _ /\ _ => split end.
    all: first [ exact I | intros C;
           first [ gap_cell MU SG0 SGH C
                 | apply rw_C4_cell; exact HI | apply rw_C4_cell; exact HS | apply rw_C8_cell; exact HB ] ].
  - eapply ds6u_arrays_munch; [exact AR | exact MU | cbn [disjoint_from]; repeat split; clear - S0 SH; lia
                              | clear - S0 SH; lia | clear - S0 SH; lia].
  - unfold DS6p.ds6p_pendA in *; cbn [set_insert set_block_start set_strstart ds_pending_buf].
    eapply arr_munch; [exact PB | exact MU | rewrite Z.mul_1_l; cbn [disjoint_from]; repeat split; clear - A_sb; lia
                      | clear - IB0; lia | right; clear - IB0 BU0; lia | reflexivity].
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact TL.
  - unfold dsk_ranges in *. destruct RG as (R1 & R2 & R3 & R4 & R5 & R6).
    split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
    split; [cbn [ds_strstart set_insert set_block_start set_strstart]; clear; lia | exact R6].
  - exact DZ.
  - exact DB8.
  - unfold dsk_inv in *.
    destruct DIv as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9 & I10 & I11 & I12 & I13 & I14 & I15 & I16 & I17 & I18 & I19
                     & I20 & I21 & I22 & I23).
    refine (conj I1 (conj I2 (conj I3 (conj I4 (conj I5 (conj I6 (conj _ (conj I8 (conj _ (conj I10 (conj I11 (conj I12
             (conj I13 (conj I14 (conj I15 (conj I16 (conj I17 (conj I18 (conj I19 (conj I20 (conj I21 (conj I22 _))))))))))))))))))))));
      cbn [ds_strstart ds_insert ds_window_size set_insert set_block_start set_strstart]; clear - I7 I9; lia.
Qed.

(* ===================================================================== *)
(** ** zlib 1.4 (                 ; the P twin of ZdSetDictSrU's block): deflateSetDictionary's CLEAR_HASH stores
    `s->slid = 0` AFTER the memset, together with insert / block_start / strstart (ZdSetDictRawP.sd_mret), so the head
    stores and the struct stores are two steps: clear_head (CLEAR_HASH without slid), then the four zeroed scalars. *)

(** CLEAR_HASH's two head stores, without `slid = 0`: [clear_hash X] is [set_slid (clear_head X) 0] by computation *)
Definition clear_head (s : deflate_state) : deflate_state :=
  let s := set_head s (arr_set (ds_head s) (ds_hash_size s - 1) NIL) in
  set_head s (arr_fill (ds_head s) 0 (ds_hash_size s - 1) 0).

Lemma clear_hash_head : forall s, clear_hash s = set_slid (clear_head s) 0.
Proof. intros s. reflexivity. Qed.

(** head[hash_size - 1] = 0 and the rest zeroed (ZdParamsP.srep_clear without the slid cell) *)
Lemma srep_clear_head : forall (m m' : mem) L HA pv z X S p gh,
  srep_at m L HA pv z X S p gh ->
  munch [(DSLayout.p_head p + 2 * (ds_hash_size X - 1), DSLayout.p_head p + 2 * ds_hash_size X);
         (DSLayout.p_head p, DSLayout.p_head p + 2 * (ds_hash_size X - 1))] m m' ->
  wmono psegs m m' ->
  MemRel.cell psegs m' (DSLayout.p_head p + 2 * (ds_hash_size X - 1)) 2 0 ->
  MemRel.cells psegs m' (DSLayout.p_head p) 2 2 (ds_hash_size X - 1) (fun _ => 0) ->
  srep_at m' L HA pv z (clear_head X) S p gh.
Proof.
  intros m m' L HA pv z X S p gh SAt MU WM CL CR.
  pose proof SAt as SAt0.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DZ as (WBR & HBR & EWS & EWM & EHS & EHM & EHSh & ELB & EWSz & EWL & EPL & EHL & EBL & EPBS).
  pose proof (dsk_apart_all pv S p X APt) as AP. cbv zeta in AP.
  destruct AP as (A_zs & A_zw & A_zp & A_zh & A_zb & A_sw & A_sp & A_sh & A_sb & A_wp & A_wh & A_wb & A_ph & A_pb & A_hb).
  assert (HS0 : 1 <= ds_hash_size X) by (rewrite EHS; assert (1 = 2 ^ 0) as -> by reflexivity; apply Z.pow_le_mono_r; clear - HBR; lia).
  unfold DS6p.ds6p_SIZE in *.
  unfold clear_head, NIL. cbn [ds_head ds_hash_size set_head].
  eapply (srep_at_upd2 m m' L HA pv z z X _ S p gh _ SAt0 MU WM).
  - cbn [disjoint_from]. clear - A_wh EHL HS0. repeat split; lia.
  - cbn [disjoint_from]. clear - A_ph EHL HS0. repeat split; lia.
  - eapply zsrep_munch; [exact ZS | exact MU | exact WM | cbn [disjoint_from]; clear - A_zh EHL HS0; repeat split; lia].
  - clear - SC MU A_sh EHL HS0 S0 SH.
    (*                the two head intervals lie outside the struct (A_sh): the whole struct [0,5968) is one gap *)
    assert (SG0 : 0 <= S) by (clear - S0; lia). assert (SGH : S + 5968 <= 2^64) by (clear - SH; lia).
    gapd MU S 0 5968 ltac:(cbn [disjoint_from]; clear - A_sh EHL HS0 S0 SH; repeat split; lia).
    eapply fields_upd_all_sd; [exact SC |].
    cbn -[MemRel.cell psegs]. repeat match goal with |- _ /\ _ => split end.
    all: first [ exact I | intros C; gap_cell MU SG0 SGH C ].
  - eapply ds6u_arrays_munch; [exact AR | exact MU | cbn [disjoint_from]; clear - A_sh EHL HS0 S0 SH; repeat split; lia | lia | lia].
  - unfold DS6p.ds6p_pendA in *. cbn [ds_pending_buf set_head].
    eapply arr_munch; [exact PB | exact MU | rewrite Z.mul_1_l; cbn [disjoint_from]; clear - A_hb EHL HS0; repeat split; lia
                      | clear - DIv; unfold dsk_inv in DIv; lia | right; clear - DIv; unfold dsk_inv in DIv; lia | reflexivity].
  - unfold DS6p.ds6p_headA, MemRel.cells. cbn [ds_head set_head]. rewrite arr_len_fill, arr_len_set.
    intros i Hi. rewrite (ZdReset2P.clear_head_get (ds_head X) (ds_hash_size X) i) by (clear - EHL HS0 Hi; lia).
    destruct (Z.lt_ge_cases i (ds_hash_size X - 1)) as [Hl|Hg].
    + exact (CR i ltac:(clear - Hi Hl; lia)).
    + replace i with (ds_hash_size X - 1) by (clear - EHL Hi Hg; lia). exact CL.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - cbn [ds_head set_head]. rewrite arr_len_fill, arr_len_set. reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact TL.
  - exact RG.
  - unfold dsizesP in *. cbn [ds_head set_head]. rewrite arr_len_fill, arr_len_set. exact DZ.
  - exact DB8.
  - unfold dsk_inv in *. cbn [ds_head set_head]. rewrite arr_len_fill, arr_len_set. exact DIv.
Qed.

(** insert = slid = block_start = strstart = 0 (zlib 1.4's stores after CLEAR_HASH's memset): srep_set_szero with the
    slid cell at S + 5960 *)
Lemma srep_set_szero14 : forall (m m' : mem) L HA pv z X S p gh,
  srep_at m L HA pv z X S p gh ->
  munch [(S + 152, S + 160); (S + 172, S + 176); (S + 5932, S + 5936); (S + 5960, S + 5964)] m m' -> wmono psegs m m' ->
  rw_cells psegs m' (S + AddrP.o_deflate_state__insert) [C4 (Z_to_bv 64 0)] ->
  rw_cells psegs m' (S + 5960) [C4 (Z_to_bv 64 0)] ->
  rw_cells psegs m' (S + AddrP.o_deflate_state__block_start) [C8 (Z_to_bv 64 0)] ->
  rw_cells psegs m' (S + AddrP.o_deflate_state__strstart) [C4 (Z_to_bv 64 0)] ->
  srep_at m' L HA pv z (set_insert (set_block_start (set_strstart (set_slid X 0) 0) 0) 0) S p gh.
Proof.
  intros m m' L HA pv z X S p gh SAt MU WM HI HSL HB HS.
  pose proof SAt as SAt0.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof (dsk_apart_all pv S p X APt) as AP. cbv zeta in AP.
  destruct AP as (A_zs & _ & _ & _ & _ & A_sw & A_sp & A_sh & A_sb & _ & _ & _ & _ & _ & _).
  pose proof DIv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IB0 & BU0 & _).
  unfold DS6p.ds6p_SIZE in *.
  eapply (srep_at_upd m m' L HA pv z z X (set_insert (set_block_start (set_strstart (set_slid X 0) 0) 0) 0) S p gh _ SAt0 MU WM).
  - cbn [disjoint_from]. repeat split; clear - A_sw; lia.
  - cbn [disjoint_from]. repeat split; clear - A_sp; lia.
  - cbn [disjoint_from]. repeat split; clear - A_sh; lia.
  - eapply zsrep_munch; [exact ZS | exact MU | exact WM | cbn [disjoint_from]; repeat split; clear - A_zs; lia].
  - (*                the write set leaves the struct's gaps [0,152) [160,172) [176,5932) [5936,5960) [5964,5968) *)
    assert (SG0 : 0 <= S) by (clear - S0; lia). assert (SGH : S + 5968 <= 2^64) by (clear - SH; lia).
    gapd MU S 0 152 ltac:(cbn [disjoint_from]; clear - S0; repeat split; lia).
    gapd MU S 160 172 ltac:(cbn [disjoint_from]; clear - S0; repeat split; lia).
    gapd MU S 176 5932 ltac:(cbn [disjoint_from]; clear - S0; repeat split; lia).
    gapd MU S 5936 5960 ltac:(cbn [disjoint_from]; clear - S0; repeat split; lia).
    gapd MU S 5964 5968 ltac:(cbn [disjoint_from]; clear - S0; repeat split; lia).
    eapply fields_upd_all_sd; [exact SC |].
    cbn -[MemRel.cell psegs]. repeat match goal with |- _ /\ _ => split end.
    all: first [ exact I | intros C;
           first [ gap_cell MU SG0 SGH C
                 | apply rw_C4_cell; exact HI | apply rw_C4_cell; exact HS | apply rw_C8_cell; exact HB
                 | apply rw_C4_cell; exact HSL ] ].
  - eapply ds6u_arrays_munch; [exact AR | exact MU | cbn [disjoint_from]; repeat split; clear - S0 SH; lia
                              | clear - S0 SH; lia | clear - S0 SH; lia].
  - unfold DS6p.ds6p_pendA in *; cbn [set_insert set_block_start set_strstart set_slid ds_pending_buf].
    eapply arr_munch; [exact PB | exact MU | rewrite Z.mul_1_l; cbn [disjoint_from]; repeat split; clear - A_sb; lia
                      | clear - IB0; lia | right; clear - IB0 BU0; lia | reflexivity].
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact TL.
  - unfold dsk_ranges in *. destruct RG as (R1 & R2 & R3 & R4 & R5 & R6).
    split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
    split; [cbn [ds_strstart set_insert set_block_start set_strstart set_slid]; clear; lia | exact R6].
  - exact DZ.
  - exact DB8.
  - unfold dsk_inv in *.
    destruct DIv as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9 & I10 & I11 & I12 & I13 & I14 & I15 & I16 & I17 & I18 & I19
                     & I20 & I21 & I22 & I23).
    refine (conj I1 (conj I2 (conj I3 (conj I4 (conj I5 (conj I6 (conj _ (conj I8 (conj _ (conj I10 (conj I11 (conj I12
             (conj I13 (conj I14 (conj I15 (conj I16 (conj I17 (conj I18 (conj I19 (conj I20 (conj I21 (conj I22 _))))))))))))))))))))));
      cbn [ds_strstart ds_insert ds_window_size set_insert set_block_start set_strstart set_slid]; clear - I7 I9; lia.
Qed.

(** a change inside the z_stream: the struct and the four arrays keep their cells *)
Lemma srep_zs : forall (m m' : mem) L HA pv z z' X S p gh lo hi,
  srep_at m L HA pv z X S p gh -> munch [(lo, hi)] m m' -> wmono psegs m m' -> pv <= lo -> hi <= pv + 112 ->
  zsrep m' pv S z' -> srep_at m' L HA pv z' X S p gh.
Proof.
  intros m m' L HA pv z z' X S p gh lo hi SAt MU WM L1 L2 ZS'.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZs & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof (dsk_apart_all pv S p X APt) as AP. cbv zeta in AP.
  destruct AP as (A_zs & A_zw & A_zp & A_zh & A_zb & _ & _ & _ & _ & _ & _ & _ & _ & _ & _).
  pose proof DIv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IS & SU & IW & WU & IP & PU & IH & HU & IB & BU).
  unfold DS6p.ds6p_SIZE in *.
  unfold srep_at, srep_at_hz. split; [exact ZS'|].
  split; [exact PSTRM|]. split; [exact S0|]. split; [exact S8|]. split; [exact SH|]. split; [exact GZ|].
  split; [eapply fields_munch; [exact SC | exact DS6p.ds6p_layout_within | exact MU
                               | cbn [disjoint_from]; unfold DS6p.ds6p_SIZE; split; [clear - A_zs L1 L2; lia | exact I]
                               | clear - S0; lia | unfold DS6p.ds6p_SIZE; clear - SH; lia]|].
  split; [eapply ds6u_arrays_munch; [exact AR | exact MU | cbn [disjoint_from]; split; [clear - A_zs L1 L2; lia | exact I]
                                    | clear - S0; lia | clear - SH; lia]|].
  split; [exact TL|]. split; [exact RG|]. split; [exact DZs|]. split; [exact DB8|].
  split; [eapply arr_munch; [exact WA | exact MU | rewrite Z.mul_1_l; cbn [disjoint_from]; split; [clear - A_zw L1 L2; lia | exact I]
                            | clear - IW; lia | right; clear - IW WU; lia | reflexivity]|].
  split; [eapply arr_munch; [exact PA | exact MU | cbn [disjoint_from]; split; [clear - A_zp L1 L2; lia | exact I]
                            | clear - IP; lia | right; clear - IP PU; lia | reflexivity]|].
  split; [eapply arr_munch; [exact HD | exact MU | cbn [disjoint_from]; split; [clear - A_zh L1 L2; lia | exact I]
                            | clear - IH; lia | right; clear - IH HU; lia | reflexivity]|].
  split; [eapply arr_munch; [exact PB | exact MU | rewrite Z.mul_1_l; cbn [disjoint_from]; split; [clear - A_zb L1 L2; lia | exact I]
                            | clear - IB; lia | right; clear - IB BU; lia | reflexivity]|].
  split; [exact BLK|].
  split; [unfold dsk_wr in *; destruct WRb as (W1 & W2 & W3 & W4 & W5 & W6);
          repeat match goal with |- _ /\ _ => split end; eapply wr_at_transport; eassumption|].
  exact (conj APt DIv).
Qed.

(** zsrep across new input cursors (+ 0x1bc / + 0x1c0) *)
Lemma zsrep_cursors : forall (m m' : mem) pv S z (a b : word),
  zsrep m pv S z -> munch [(pv, pv + 12)] m m' -> wmono psegs m m' ->
  rw_cells psegs m' (pv + AddrP.o_z_stream__next_in) [C8 a] ->
  rw_cells psegs m' (pv + AddrP.o_z_stream__avail_in) [C4 b] ->
  zsrep m' pv S z.
Proof.
  intros m m' pv S z a b ZS MU WM NI AI.
  destruct ZS as (CST & CZA & CZF & COP & CTI & CTO & CDT & CAD & (ma0 & EMA & CMS) & (ni & ai & no & ao & rs & CNI & CAI & CNO & CAO & CRS)
                  & R1 & R2 & R3 & R4 & PV0 & PV8 & PVH).
  unfold zsrep, zsrep_hz.
  split; [eapply rw_cells_transport; [exact CST | exact MU | exact WM | cbn; lia]|].
  split; [eapply rw_cells_transport; [exact CZA | exact MU | exact WM | cbn; lia]|].
  split; [eapply rw_cells_transport; [exact CZF | exact MU | exact WM | cbn; lia]|].
  split; [eapply rw_cells_transport; [exact COP | exact MU | exact WM | cbn; lia]|].
  split; [eapply rw_cells_transport; [exact CTI | exact MU | exact WM | cbn; lia]|].
  split; [eapply rw_cells_transport; [exact CTO | exact MU | exact WM | cbn; lia]|].
  split; [eapply rw_cells_transport; [exact CDT | exact MU | exact WM | cbn; lia]|].
  split; [eapply rw_cells_transport; [exact CAD | exact MU | exact WM | cbn; lia]|].
  split; [exists ma0; split; [exact EMA | eapply rw_cells_transport; [exact CMS | exact MU | exact WM | cbn; lia]]|].
  split.
  { exists a, b, no, ao, rs. split; [exact NI|]. split; [exact AI|].
    split; [eapply rw_cells_transport; [exact CNO | exact MU | exact WM | cbn; lia]|].
    split; [eapply rw_cells_transport; [exact CAO | exact MU | exact WM | cbn; lia]|].
    eapply rw_cells_transport; [exact CRS | exact MU | exact WM | cbn; lia]. }
  exact (conj R1 (conj R2 (conj R3 (conj R4 (conj PV0 (conj PV8 PVH)))))).
Qed.

(** zsrep across strm->adler (the wrap = 1 path's adler32 of the dictionary) *)
Lemma zsrep_adler : forall (m m' : mem) pv S z ad,
  zsrep m pv S z -> munch [(pv + 96, pv + 104)] m m' -> wmono psegs m m' ->
  rw_cells psegs m' (pv + AddrP.o_z_stream__adler) [C8 (Z_to_bv 64 ad)] -> 0 <= ad < 2^64 ->
  zsrep m' pv S (zs_set_adler ad z).
Proof.
  intros m m' pv S z ad ZS MU WM AD ADR.
  destruct ZS as (CST & CZA & CZF & COP & CTI & CTO & CDT & CAD & (ma0 & EMA & CMS) & (ni & ai & no & ao & rs & CNI & CAI & CNO & CAO & CRS)
                  & R1 & R2 & R3 & R4 & PV0 & PV8 & PVH).
  unfold zsrep, zsrep_hz. cbn [zs_total_in zs_total_out zs_adler zs_data_type zs_msg zs_set_adler].
  split; [eapply rw_cells_transport; [exact CST | exact MU | exact WM | cbn; lia]|].
  split; [eapply rw_cells_transport; [exact CZA | exact MU | exact WM | cbn; lia]|].
  split; [eapply rw_cells_transport; [exact CZF | exact MU | exact WM | cbn; lia]|].
  split; [eapply rw_cells_transport; [exact COP | exact MU | exact WM | cbn; lia]|].
  split; [eapply rw_cells_transport; [exact CTI | exact MU | exact WM | cbn; lia]|].
  split; [eapply rw_cells_transport; [exact CTO | exact MU | exact WM | cbn; lia]|].
  split; [eapply rw_cells_transport; [exact CDT | exact MU | exact WM | cbn; lia]|].
  split; [exact AD|].
  split; [exists ma0; split; [exact EMA | eapply rw_cells_transport; [exact CMS | exact MU | exact WM | cbn; lia]]|].
  split.
  { exists ni, ai, no, ao, rs.
    split; [eapply rw_cells_transport; [exact CNI | exact MU | exact WM | cbn; lia]|].
    split; [eapply rw_cells_transport; [exact CAI | exact MU | exact WM | cbn; lia]|].
    split; [eapply rw_cells_transport; [exact CNO | exact MU | exact WM | cbn; lia]|].
    split; [eapply rw_cells_transport; [exact CAO | exact MU | exact WM | cbn; lia]|].
    eapply rw_cells_transport; [exact CRS | exact MU | exact WM | cbn; lia]. }
  exact (conj R1 (conj R2 (conj ADR (conj R4 (conj PV0 (conj PV8 PVH)))))).
Qed.
