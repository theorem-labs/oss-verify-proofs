(*         (Part D, ZD_P_SMALLS,           ): ZdStmt2DP.deflateReset_stmtP (with prelro_cells0) for ZdRepP.srep_def0,
   the twin of                 (            's;                          ): deflateReset = its frame, deflateResetKeep
   (ZdResetP.deflateResetKeep_gen, called inside the frame), and on Z_OK lm_init inline (ZdReset2RawP's walks:
   window_size, CLEAR_HASH with memset (DP/F_memset), the configuration_table row, the match state). srep_at is moved
   by ZdUpdP.srep_at_upd2 (head rewritten) and ZdCellsP (head as a byte block, 8-byte stores over two fields). ZdLiftP
   carries the theorem to the twin srep_def. NEW. *)
(* zlib 1.4 (                 ; made from DU/Zd/ZdReset2U's 1.4 text by a token merge,                      ): the
   statement (ZdStmt2DP.deflateReset_stmtP) names Api14.deflateReset14_m. The walk is ZdReset2RawP's 1.4 one: the frame
   holds s2; after the memset ONE 8-byte store clears matches and insert (two fields: the scalars move with them) and
   `sw zero,32(s2)` clears slid (4 bytes at S + 5960 that no field names yet: taken as a byte block of the writable
   struct, junk_CB4, and left inside the write set; when the lead's slid field lands, that store becomes set_slid). New model
   lemmas: lm_set14, lm_init14_set, lm14_strm, tree_lens_lm14, drk14_raw, dr14_ok, dr14_bad, and dr14_eq (the two rows
   agree on a state with gzhead = 0 and matches = 0: deflateInit2_'s twin). The 1.3.1 model lemmas are kept. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate DeflateApi2 DeflateLz Trees TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Api14.   (* zlib 1.4: deflateReset14_m, lm_init14 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP F_memset.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require DSLayout MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zd Require DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require ArmStmtP. (*     ,             (             ): was D17b.DslSpec *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require RDriver_iface.   (* PRELRO_LO / PRELRO_HI, qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Ck Require CkStmtDP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Sp Require P_zmisc.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require Import ZdModelU.   (* image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdRawU.   (* image-free names, imported by name *)
Import ZdRawU(land3_mod4, dstatus_ok, dbound_fixed, dbound_store, dbound_res, dbound_res_tight, dbound_res_store,
  dbound_res_fixed, gz_strl, dwrap_hdr, sx32_add2_lo32, hcrc2, dwrap_nohdr, dwrap, dbound_bad).
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zd Require Import ZdRawP ZdRepP ZdFrameP ZdSmallP ZdUpdP ZdCellsP ZdResetRawP ZdReset2RawP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmt2DP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zd Require ZdResetP.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdReset2P () := KReplay.lz_vm "##L\I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf$5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!uU>Z01!s`>t!sB<3pow!s}@2!tz82or!w4?!vI,1C!ua8not!s~9eq00C4ELinuxProcessSemantics?!s<2>Riscv!sE+5wviewC:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b2DP5DPImg5psegsC9!snU3Lib3Mem2waK!y8C2K!uv;1!sbD1!tk[8PropExec7seg_rom!wd86eq_ind!wg84True!{#:5False!y-/!s_4!x}99!s_$_ind!sE88!t^%_rI!y/J<MemImageType7Segment!yn\<find_s!sl%C!#43?;bv_unsigned!#3&;4bool!t\M!uC0<seg_writable!uFZ?!uA&_byte_at!tWX9seg!sg$s!#3a;4to_N!#4#<sub!sa=of_N!tfX8!tf$aseC!wE<and!tH=3le!sC>addC6!}1,!}&36images5PlainA!s+$!yN'_000!sa]1!sa]2!sa]3!v#<9leb_spec0!{L<7reflect!~m4!{o3!#:V<>pow_pos_nonneg!sN<:pow!sJ&!t:=list01I4!sj&9micromega:ZM!s1';!t#%Proof0!uQ=!sr%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eK!#7p4!u@-uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr03!sIE2!sIE1!tbD3Op203K!v=A!uuG6!t9I5!sqF3!x;<8B!sJ&!sH6!{+-CZ!sT$Checker_sound!sXA=!sX0!sR6!zx&4find!~,B2!uYF7!#C'd@p_!#=,-_!wkG5!#CZ^;wa!#=q'!z9E7!t9_3mrd".
(*      (             ): qualified ArmStmtP.x written D17b.DP.Tr2.ArmStmtP.x in full, because a same-named twin is loaded later through another import; nothing else changed *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     speed (             ,                 step 1): no zify_cheap_cleanup pass in lia *)
Open Scope Z_scope.

Module OP := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.
#[local] Abbreviation mem := (word -> option byte).

(*               (G08 speed,     ; proofs only, every statement unchanged; the method of my ZdInitRsP         , helper names
   suffixed _r2): the 60-field split by fields_upd_all_r2 (one cbn for the 60 per-field implications) and the write set's
   GAPS (one disjointness fact per gap, one closed boolean per field) *)
Lemma dfrom_sub_r2 : forall W a n a' n', disjoint_from W a n -> a <= a' -> a' + n' <= a + n -> disjoint_from W a' n'.
Proof.
  induction W as [|[lo hi] W IH]; cbn [disjoint_from]; intros a n a' n' D H1 H2; [exact I|].
  destruct D as [D1 D2]. split; [lia| exact (IH _ _ _ _ D2 H1 H2)].
Qed.
Lemma cell_munch_gap_r2 : forall W (m m' : mem) S g1 g2 o w v,
  munch W m m' -> disjoint_from W (S + g1) (g2 - g1) -> 0 <= S -> S + 5968 <= 2^64 ->
  ((0 <=? g1) && (g2 <=? 5968) && (g1 <=? o) && (o + Z.of_nat w <=? g2))%bool = true ->
  MemRel.cell psegs m (S + o) w v -> MemRel.cell psegs m' (S + o) w v.
Proof.
  intros W m m' S g1 g2 o w v MU D SG0 SGH B C.
  rewrite !Bool.andb_true_iff, !Z.leb_le in B. destruct B as (((B1 & B2) & B3) & B4).
  eapply cell_munch; [exact C | exact MU | lia | lia |]. eapply dfrom_sub_r2; [exact D | lia | lia].
Qed.
Fixpoint fupd_all_r2 (m m' : mem) (A : Z) (L : list (Z * nat)) (vs vs' : list Z) : Prop :=
  match L, vs, vs' with
  | [], [], [] => True
  | (o, w) :: L', v :: vs1, v' :: vs1' =>
      (MemRel.cell psegs m (A + o) w v -> MemRel.cell psegs m' (A + o) w v') /\ fupd_all_r2 m m' A L' vs1 vs1'
  | _, _, _ => False
  end.
Lemma fields_upd_all_r2 : forall (m m' : mem) A L vs vs',
  MemRel.fields psegs m A L vs -> fupd_all_r2 m m' A L vs vs' -> MemRel.fields psegs m' A L vs'.
Proof.
  intros m m' A L. induction L as [|[o w] L IH]; intros [|v vs] [|v' vs'] HF HU;
    cbn [MemRel.fields fupd_all_r2] in HF, HU |- *; try contradiction; try exact I.
  destruct HF as (C & HF). destruct HU as (U & HU). split; [exact (U C)| exact (IH vs vs' HF HU)].
Qed.
Local Ltac gapd MU Sv g1 g2 prover :=
  lazymatch type of MU with munch ?W _ _ =>
    let G := fresh "GAP" in assert (G : disjoint_from W (Sv + g1) (g2 - g1)) by prover end.
Local Ltac gap_cell MU SG0 SGH C :=
  match goal with G : disjoint_from _ (_ + ?g1) (?g2 - _) |- _ =>
    apply (cell_munch_gap_r2 _ _ _ _ g1 g2 _ _ _ MU G SG0 SGH); [reflexivity | exact C] end.
(* an `outside` conjunction from a longer one: its conjuncts by assumption (tauto searched the disjunctions: 2.7 s) *)
Local Ltac subo H := decompose [and] H; repeat match goal with |- _ /\ _ => split end; first [assumption | exact I].

(* ===================================================================== *)
(** ** the model *)

Lemma drk_raw : forall ds z, deflateStateCheck ds = false ->
  deflateResetKeep (set_strm ds (cstrm_of_call (mkZCall [] 0 z))) = (tr_init (ZdResetP.rk_mid ds z), Z_OK).
Proof.
  intros ds z CHK. unfold deflateResetKeep.
  replace (deflateStateCheck (set_strm ds (cstrm_of_call (mkZCall [] 0 z)))) with false by (rewrite <- CHK; reflexivity).
  cbv zeta. unfold ZdResetP.rk_mid, rk_wrap, ZdResetP.rk_cs. rewrite !ZdResetP.wrap_s2.
  destruct (ds_wrap ds <? 0); reflexivity.
Qed.

Lemma dr_ok : forall ds z, deflateStateCheck ds = false ->
  deflateReset_m ds (mkZCall [] 0 z)
  = (lm_init (tr_init (ZdResetP.rk_mid ds z)), zret_of_cs (ds_strm (lm_init (tr_init (ZdResetP.rk_mid ds z)))) Z_OK).
Proof. intros ds z CHK. unfold deflateReset_m, deflateReset. rewrite (drk_raw ds z CHK). reflexivity. Qed.

Lemma dr_bad : forall ds z, deflateStateCheck ds = true ->
  deflateReset_m ds (mkZCall [] 0 z)
  = (set_strm ds (cstrm_of_call (mkZCall [] 0 z)), zret_of_cs (cstrm_of_call (mkZCall [] 0 z)) Z_STREAM_ERROR).
Proof.
  intros ds z CHK. unfold deflateReset_m, deflateReset, deflateResetKeep.
  replace (deflateStateCheck (set_strm ds (cstrm_of_call (mkZCall [] 0 z)))) with true by (rewrite <- CHK; reflexivity).
  reflexivity.
Qed.

(** lm_init's fields (configuration_table's row through cfg_eta, so the let reduces) *)
Lemma lm_fin : forall s,
  let d := lm_init s in
  ds_window_size d = 2 * ds_w_size s
  /\ ds_head d = arr_fill (arr_set (ds_head s) (ds_hash_size s - 1) NIL) 0 (ds_hash_size s - 1) 0
  /\ ds_max_lazy_match d = cfg_lazy (ds_level s) /\ ds_good_match d = cfg_good (ds_level s)
  /\ ds_nice_match d = cfg_nice (ds_level s) /\ ds_max_chain_length d = cfg_chain (ds_level s)
  /\ ds_strstart d = 0 /\ ds_block_start d = 0 /\ ds_lookahead d = 0 /\ ds_insert d = 0
  /\ ds_prev_length d = 2 /\ ds_match_length d = 2 /\ ds_match_available d = 0 /\ ds_ins_h d = 0
  /\ ds_status d = ds_status s /\ ds_pending d = ds_pending s /\ ds_pending_out d = ds_pending_out s
  /\ ds_wrap d = ds_wrap s /\ ds_bi_valid d = ds_bi_valid s /\ ds_bi_buf d = ds_bi_buf s
  /\ ds_w_bits d = ds_w_bits s /\ ds_hash_bits d = ds_hash_bits s /\ ds_level d = ds_level s
  /\ ds_w_size d = ds_w_size s /\ ds_w_mask d = ds_w_mask s /\ ds_hash_size d = ds_hash_size s
  /\ ds_hash_mask d = ds_hash_mask s /\ ds_hash_shift d = ds_hash_shift s /\ ds_lit_bufsize d = ds_lit_bufsize s
  /\ ds_pending_buf_size d = ds_pending_buf_size s /\ ds_window d = ds_window s /\ ds_prev d = ds_prev s
  /\ ds_pending_buf d = ds_pending_buf s /\ ds_gzhead d = ds_gzhead s /\ ds_self_blk d = ds_self_blk s
  /\ ds_window_blk d = ds_window_blk s /\ ds_prev_blk d = ds_prev_blk s /\ ds_head_blk d = ds_head_blk s
  /\ ds_pending_buf_blk d = ds_pending_buf_blk s /\ ds_strm d = ds_strm s /\ ds_high_water d = ds_high_water s.
Proof.
  intros s. cbv zeta. unfold lm_init. rewrite cfg_eta.
  repeat match goal with |- _ /\ _ => split end; reflexivity.
Qed.

Lemma tree_lens_lm : forall s, tree_lens s -> tree_lens (lm_init s).
Proof. intros s H. unfold lm_init. rewrite cfg_eta. exact H. Qed.

(** the cleared head: all NIL *)
Lemma clear_head_get : forall h n i, n = arr_len h -> 1 <= n -> 0 <= i < n ->
  arr_get (arr_fill (arr_set h (n - 1) NIL) 0 (n - 1) 0) i = 0.
Proof.
  intros h n i En Hn Hi. rewrite arr_get_fill.
  unfold arr_inb. rewrite arr_len_set.
  destruct (Z.ltb_spec i (n - 1)) as [Hl|Hl].
  - replace ((0 <=? i) && (i <? 0 + Z.max 0 (n - 1)) && ((0 <=? i) && (i <? arr_len h)))%bool with true; [reflexivity|].
    symmetry. repeat (apply andb_true_intro; split); apply Z.leb_le || apply Z.ltb_lt; lia.
  - replace ((0 <=? i) && (i <? 0 + Z.max 0 (n - 1)) && ((0 <=? i) && (i <? arr_len h)))%bool with false.
    + replace i with (n - 1) by lia. rewrite arr_get_set_same by lia. reflexivity.
    + symmetry. apply andb_false_intro1. apply andb_false_intro2. apply Z.ltb_ge. lia.
Qed.

(** the configuration table, read through an untouched .data.rel.ro *)
Lemma cfg_tab_cells : forall (m : mem), D17b.DP.Tr2.ArmStmtP.prelro_cells0 m ->
  ro_cells psegs m AddrP.d_configuration_table [CB 160 cfg_tab_bytes].
Proof.
  intros m URO. apply (P_zmisc.ro_CB_pristine m AddrP.d_configuration_table 160 cfg_tab_bytes URO).
  - vm_compute. reflexivity.
  - unfold DP.RDriver_iface.PRELRO_LO. lia.
  - unfold DP.RDriver_iface.PRELRO_HI. lia.
Qed.

(** lm_init in setter form (the row through cfg_eta), so a projection of it reduces *)
Definition lm_set (s : deflate_state) : deflate_state :=
  set_ins_h (set_match_available (set_match_length (set_prev_length (set_insert (set_lookahead (set_block_start
    (set_strstart (set_max_chain_length (set_nice_match (set_good_match (set_max_lazy_match
      (clear_hash (set_window_size s (2 * ds_w_size s))) (cfg_lazy (ds_level s))) (cfg_good (ds_level s)))
      (cfg_nice (ds_level s))) (cfg_chain (ds_level s))) 0) 0) 0) 0) (MIN_MATCH - 1)) (MIN_MATCH - 1)) 0) 0.

Lemma lm_init_set : forall s, lm_init s = lm_set s.
Proof. intros s. unfold lm_init, lm_set. cbv zeta. rewrite cfg_eta. reflexivity. Qed.

Lemma lm_strm : forall s, ds_strm (lm_init s) = ds_strm s.
Proof. intros s. rewrite lm_init_set. reflexivity. Qed.

(* ===================================================================== *)
(** ** the model at zlib 1.4 (                 ): the row is Api14.deflateReset14_m = Api14.deflateResetKeep14 (ZdResetU's
       rk_end) then Api14.lm_init14 (1.3.1's lm_init plus matches := 0 after CLEAR_HASH). The 1.3.1 lemmas above stay
       for their other citers. Names as s3's DUA/Zd/ZdReset2A1 (lm_set14, lm_init14_set, lm14_strm, tree_lens_lm14). *)

Definition lm_set14 (s : deflate_state) : deflate_state :=
  set_ins_h (set_match_available (set_match_length (set_prev_length (set_insert (set_lookahead (set_block_start
    (set_strstart (set_max_chain_length (set_nice_match (set_good_match (set_max_lazy_match
      (set_matches (clear_hash (set_window_size s (2 * ds_w_size s))) 0)
      (cfg_lazy (ds_level s))) (cfg_good (ds_level s)))
      (cfg_nice (ds_level s))) (cfg_chain (ds_level s))) 0) 0) 0) 0) (MIN_MATCH - 1)) (MIN_MATCH - 1)) 0) 0.

Lemma lm_init14_set : forall s, lm_init14 s = lm_set14 s.
Proof. intros s. unfold lm_init14, lm_init14_c, lm_set14. cbv zeta. rewrite cfg_eta. reflexivity. Qed.

Lemma lm14_strm : forall s, ds_strm (lm_init14 s) = ds_strm s.
Proof. intros s. rewrite lm_init14_set. reflexivity. Qed.

Lemma tree_lens_lm14 : forall s, tree_lens s -> tree_lens (lm_set14 s).
Proof. intros s H. exact H. Qed.

(** deflateResetKeep14 on the driver's call, without the _m wrapper (ZdResetP.drk_ok's steps) *)
Lemma drk14_raw : forall ds z, deflateStateCheck ds = false ->
  deflateResetKeep14 (set_strm ds (cstrm_of_call (mkZCall [] 0 z))) = (ZdResetP.rk_end ds z, Z_OK).
Proof.
  intros ds z CHK. unfold deflateResetKeep14.
  replace (deflateStateCheck (set_strm ds (cstrm_of_call (mkZCall [] 0 z)))) with false by (rewrite <- CHK; reflexivity).
  rewrite ZdResetP.rk_prefix_mid. cbv zeta.
  change (if ds_level (set_gzhead (ZdResetP.rk_mid ds z) 0) =? 0 then ds_matches (set_gzhead (ZdResetP.rk_mid ds z) 0) else 0)
    with (ZdResetP.rk_mt ds).
  unfold ZdResetP.rk_end, ZdResetP.rk_post. cbv zeta.
  reflexivity.
Qed.

Lemma dr14_ok : forall ds z, deflateStateCheck ds = false ->
  deflateReset14_m ds (mkZCall [] 0 z)
  = (lm_init14 (ZdResetP.rk_end ds z), zret_of_cs (ds_strm (lm_init14 (ZdResetP.rk_end ds z))) Z_OK).
Proof. intros ds z CHK. unfold deflateReset14_m, deflateReset14. rewrite (drk14_raw ds z CHK). reflexivity. Qed.

Lemma dr14_bad : forall ds z, deflateStateCheck ds = true ->
  deflateReset14_m ds (mkZCall [] 0 z)
  = (set_strm ds (cstrm_of_call (mkZCall [] 0 z)), zret_of_cs (cstrm_of_call (mkZCall [] 0 z)) Z_STREAM_ERROR).
Proof.
  intros ds z CHK. unfold deflateReset14_m, deflateReset14, deflateResetKeep14.
  replace (deflateStateCheck (set_strm ds (cstrm_of_call (mkZCall [] 0 z)))) with true by (rewrite <- CHK; reflexivity).
  reflexivity.
Qed.

(** the two rows agree on a state whose gzhead is 0 (deflateInit2_'s twin): 1.4's extra stores (gzhead := 0; matches,
    which _tr_init's init_block has just cleared, := 0 again in lm_init; the match state before lm_init re-sets it)
    then change nothing *)
Lemma lm14_of_rk : forall T mt, ds_matches T = 0 -> lm_set14 (ZdResetP.rk_post T mt) = lm_set T.
Proof. intros T mt HM. destruct T. simpl in HM. subst. reflexivity. Qed.

Lemma set_gzhead_same : forall X, set_gzhead X (ds_gzhead X) = X.
Proof. intros X. destruct X. reflexivity. Qed.

Lemma dr14_eq : forall ds z, ds_gzhead ds = 0 ->
  deflateReset14_m ds (mkZCall [] 0 z) = deflateReset_m ds (mkZCall [] 0 z).
Proof.
  intros ds z GZ. destruct (deflateStateCheck ds) eqn:CHK.
  - rewrite (dr14_bad ds z CHK), (dr_bad ds z CHK). reflexivity.
  - rewrite (dr14_ok ds z CHK), (dr_ok ds z CHK).
    assert (E : lm_init14 (ZdResetP.rk_end ds z) = lm_init (tr_init (ZdResetP.rk_mid ds z))).
    { assert (EG : set_gzhead (ZdResetP.rk_mid ds z) 0 = ZdResetP.rk_mid ds z)
        by (rewrite <- GZ; exact (set_gzhead_same (ZdResetP.rk_mid ds z))).
      rewrite lm_init14_set, lm_init_set. unfold ZdResetP.rk_end. rewrite EG.
      apply lm14_of_rk. reflexivity. }
    rewrite E. reflexivity.
Qed.

(* ===================================================================== *)
(** ** footprints *)

(** a u16 cell inside a writable range, as the walk's rw_cells *)
Lemma cell_rw_C2_in : forall (m : mem) a v A n, MemRel.cell psegs m a 2 v -> wr_at psegs m A n ->
  A <= a -> a + 2 <= A + n -> 0 <= a -> rw_cells psegs m a [C2 (Z_to_bv 64 v)].
Proof.
  intros m a v A n C W H1 H2 H3. pose proof W as (WB0 & WB1 & _).
  split; [apply (CellBridge.cell_ro_cells_C2 psegs m a v C); lia|].
  cbn [cells_size csize]. apply (wr_at_sub m A n); first [exact W | lia].
Qed.

(** zlib 1.4 (                 ): deflateReset also stores slid := 0, the 4 bytes at S + 5960, which no field of the
    layout names yet (E1/DSLayout: junk bytes). The walk needs them as a cell of SOME bytes: a writable byte outside
    the image is a byte of the memory map (DU/RHeapTailU.heap_byte_rd's proof, word for word; that text's imports are
    the allocator's, so it is not Required here), hence four of them are a [CB 4] cell. *)
Lemma out_byte_rd : forall (m : mem) x, 0 <= x < 2^64 -> (x < AddrP.img_lo \/ AddrP.img_hi <= x) ->
  wview psegs m (wa x) <> None -> mrd psegs m (wa x) <> None.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdReset2P ()) [] "#179p%1p%2p%3p%4p%5p%6p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1O1S14!s/'5O1S16O1g002;S17Q10Q11Q!sG%S18O1S19pB1000g002]S1:g003;S1;g003VS1<g0042S1=f0O2S1>g004PS1?f0g004lg005IS1@!tV$!tN$S1AQ1@Q!tI%BO2S1CO2O2S1Dg005gS1EQ1?f1Q!sZ&!s%>5!u<%!s$3S1FO2Q1<!shF2!v:%6AS1G!s4$GQ!s/,!t|&H!t49!s$/S1If1O2O!sr$fS1Jg007?S1KQ19g007YS1Lg008VS1Mf3g009^S1Nf2O1O3g00:]S1OQ!w3%PO3O1f4Q1Nf!tN$!sh%;?S1QQ19f0O2Q!s}$f5Q1Nf!wm$f0O3Q17Q18!sA&7Q1Nf6!tg%R!sD%J!sA%!sM'9f1g00;YS1SQ18!x$%Tg00<;S1UQ1MQ1Nf7O1O2i201xi211bn10112000021012100Q!t{%i221EpB1122f1!tS,8!sj'1Q1TO3!tN'!t>$1O2!sc$S1Vg00=D!s@,2O2!tu+p-0!y[$=`S1Wg00><S1Xi231o!tZ%3!tZ%!s#$i241epB0124g00>YQ1Pf0O6Q1Xg00?5S1YQ1Xf0O2i252H0pB2125i261H!s[$6!v@$VO!sj&2!s+$1f0O1!uD&6Q1Nf!z-$!u/$Q1Y!vr-!vP'6O!uO'O1!xU$?TS1Z!sI$P!s+$!wI10Q1TQ17g00@2S1[!xX%A1S1\Q1Mg00B5S1]Q16!wS+!{7$3!yK&B_S1^!sZ%C?S1_f0!}|$DAS1`g00EHS1a!s:&FGS1bg00FeS1cQ!sz+8O1!zp$GBS1dg00G`S1ef0!yN%fO2!uD&n0!w&&!xk$Q1Pi273seg!y#/112700!y94!vK%!vk$3Q1ZQ1:f6Q1:!v#-[!s/$\Q1Mf0!uU,Q!uP$Q!uK%Q1`Q!uA%Q1bQ1cf1Q!tl?!tS27!zf&i281z!tX$8!tX$7Q1[O1!t7$!s1%g00H^S1gg00I<S1hQ1Ff6O2S1iQ1hg00IYS1jf6!ts+2S1k!#3hI!#3`03O!#3VElO!{p$SQ1[g00J6S1mO2S1n!u#-Q1gQ1hQ1lf6O2!s0$!t^MG!s/'HO1S1o!t\Cp!t\0K1S1qO2S1r!t\6p!t\YGQ!tTEs!tT1lS1tO2S1u!tT6s!tT/I!s^0LgS1vO2S1wQ1O!s[$!yY1!s401!s4?!tC,!{50f0!z}A8!z}W!|R%g00MbS1x!zZ&g00NES1yQ1<!s8&Q1i!un&Ff7O2!tW$!sE'8O2!}/4!vW/f1!s_$jf:!{J/zQ1lO2S1{O2Q!z=::!tA&zQ!y?'!y/9!sN-!x9&!x%9!sN-!x%&!wqf!wX?;!wXWf1!vv&9O2S1|Q1xQ!vK+}!w<'!s7%Q1{O2S1~!v~&;!v~,!sV%20!wo-jf<!sF41!x#@g00NhS22f1O2S23!wm;>O2S24!tR&>!xR-25!x#B>!wW%25!x#B!sN-!x#]S26!x&O?!x&=S27!x,Djf=!w448!x:$!vO&9!w^'!s6$Q24O2S2:!vq&?O2S2;!x'-lf@O2S2<!wv@Q22Q22O2S2=!wr4!};+B!wg/>!wg$S2?!wj=B!wB&>!wjB!sN-!wj_@!wjOC!wj?A!wjDlfAO2S2BQ1xQ!v%+C!w9&!s7&Q2!wR$D!v\&C!xC/!sV$E!|q0D!sF4F!wy>!wn423!wM;FO2S2G!tT&F!x2/H!w_BF!w_&H!w_QS2I!s73J!wbOG!wb?K!|NFE!vi4L!|N$!v&&M!w;'!s6$Q2GO2S2N!vL&!s3$O!w`-pfHO2S2P!wSP=!wS4!|T+J!wH/Q!wH$S2R!wK=J!wK&Q!wKSS!s73T!wKOK!wK?U!wKDpfIO2S2V!|/$!u\'W!|/'!s7%Q2RO2S2X!v7&K!w|/!sV$Y!|/0L!sF4Z!wZ`23!w9;NO2S2[!te&N!tE/!wHAS2\!w:3]!s73^!wKOO!wK?_!{pFM!vR4`!{p$!uZ&a!v|'!s6$Q2[O2S2b!u|&OO2S2c!wI-sfPO2S2d!w<a=!w<4!|%+R!|%/e!w4$S2f!w7@g!s73h!w73i!w7OS!w7?j!w7DsfQO2S2k!{\$!u7'l!{\'!s7%Q2fO2S2m!uj&S!yu2S2n!{\0T!sF4o!wFq23!v}>p!s73q!s73r!s71!v}AW!v}?s!{6FU!v+4tg00OHQ1AQ1BO2S2uQ1?Q1=Q1AO!#_W$=!s?$!s<'CO2!#aq$!s+%S2v!sK'AO2S2wQ1Wg00P0!sw%f1O3pB0000i292HapB0129S2xQ!sP$!sa'!s{/!sF$yp-0Q1:g00PTS2zg00Q4S2{O1g00Q`S2|Q!s3&R@Q1:!#GK$}g00R^S2~Q1:!sB$S<S30g00S`S31!s;'TKS32g00TjS33Q33g00UJS34g00UjS35Q!sQ&Q32Q!sG$Q!sB$VNS36!t`%W9!s-&\Q1:Q13O2S37g00X?S38!s9$!w$'O3S39g00XbS3:Q!sC&lO2S3;O4g00YIS3<O7S3=Q1OQ33O1Q30!tO7Q!tf9Q!ta$!t#'FO2S3>Q3:Q37O4Q!t$%?!t$Bg00Yi!tAV7g00ZMS3@Q3>!t;&!tsHIO2S3A!ts0O7!tr'g00[4!sj7f3O6S3BO8S3CO8S3DO8g00[X!sR,4O2S3Eg00\:f0f2Q1QQ1^Q22O!#R~$^g00\lf0f2O2Q22O3dg00]X!ta$=f1O3O4S3Fi2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x1!{;$=i2>4__p!s4%>!z~%!}'&!#^D+2S3G!xq&H!sC$F!zz$3IQ!#j@$2Q!#i^'If2O2O2f4!|w&3J!s/'K!|:-=!s+$>f0!#5&&!#3D%Q1m!#3E&!s1&bQ1cfYQ1dQ1e!s9$!z`$!#3P6!#38$YfKfOfWO5i2?7__arith!un$?S3Li2@6__sat7!s9$@i2A!s6%8!s6$A!#6`q=!#6`<3M!s73N!s73O!uU2!#6#>ei2B2l6!x3$B!#6w$JQ2tO1S3PQ2uQ2vQ2xQ2yQ3Li2C!uj%6!uj$C!v$%S3Q!#=urQ22g00^7S3RO2S3S!v'>T!s73U!s73V!v'QD1n!v&$Df0O1i2E1ri2F1ln10212112E01!#gQ$F1112D!uz$1!s+$Ei2G2l5!sd$G!vh+kO1S3WQ2lQ2mQ!#=@'!#=%r1gQ3R!|h%X!vL>Y!s73Z!s73[!vLNf1Q2tQ!xmv3R!#VY$3\!uB>]!s73^!s73_!xhO!w}-!{_6H!{_%5!xW$H!{e%S3`!upw!{Z%a!up>b!s73c!s73d!{ZQI2n0!uv$If0O1!{QG!|1,!|#IJ2l4!sZ$J!|#+`O1S3eQ2aQ2bQ!#JT'!#JJa3SQ1uQ!#IZ33f!s701S3!sH11Q!#HyA2k!}xr!tw&!#GT23h!s73i!}G~!}G8!th%!#9\4j!s73k!|m]!|Hb!tq&!#8J3l!s73m!tqT!{hQ!{4%!#8,s!uV&!#7T3n!s73o!y3U!w@h!#6z3!{-4q!w@TJ!#6z:K!#6z$4!w>$K!#7$$S3r!u>g!#6H3s!s73t!u>Oi2L2n!#G6$L!y^P!#6v{M2l!#vt$M!#6v'VO1S3uQ2WQ2XQ!#^o'!#^Xa3XQ1uQ!#]c33v!s73w!s71Q!#]&A2`!#8or\!#8o8x!tw3y!tw3!#8o~!#8o6\!#8o8z!s73{!~bUQ!thf!#8o4|!s73}!~bT!#8ok\!#8o8~!s7240!tqT!#8o~!#8oL\!#8o74!#DY242!y3U!w@h!#8o243!s734!w@T!#8o'!#8Jb\!#8J745!s736!tqT!#8D~!#7h$!#GXta!#5g747!s701S48!s71!#5g~!#5g8a!#5g749!s73:!{Z~!{Z9a!#5g74;!s73<!{Z~!{ZBa!#5g74=!s73>!{Z~!{+-W!y3x!#5g4?!s73@!y3U!w@h!#5g3A!s73B!w@TM!#GX:N!#GX$3!w>$N!s+$KS4C!u>g!#643D!s73E!u>Oi2O2n!$K/$O!y^P!#H-~!#H-MP2l!u4%P!#H-'LO1S4FQ2MQ2NQ!$+F'!$+<P3SQ1rQ!$&n34G!s71Q!$&5A2V!#I]`!tU&!$#x24H!tU3!#I;~!tU+!#}>24!$2R1!#:0~!tU-!#zn24J!#3YTQ!tFU!#lT34K!#37S!#H,Y!tO&!#jx24L!tOT!#Gc~!#Gc:!u4&!#i`24M!w}U!vTW!#hd24N!vTT!#>CY!tO&!#gC24O!tOT!#FU~!#FUh!ub&!#fe24P!#3%~!#3%:!#fC34Q!z&~!z&-!#ey24R!z&~!z&7!#eW24S!z&~!#D}l!u4&!#e524T!w}U!vTW!#LA3U!vTT!#D9'!#ClP!tO&!#c|24V!tOT!#CD~!#CDP!#Bh$!#chb!v8&!#cF24W!#3W2!#A1~!#A1&!#b|34X!#5-~!#5-;!#bZ24Y!#5-~!#5-+!#b824Z!#5-~!#5-5!#an3[!#5-~!#5-q!#aL4\!#5-~!#5-'!#a&4]!#5-~!#5-4!#``4^!#5-~!#5-SP!#A1m!#`>4_!#3%~!#3%:!#_t4`!z&~!z&-!#_R3a!z&~!z&7!#_03b!z&~!yT-!#3%h!#^f3c!w}T!vTX!#^D3d!vTTP!#8$^!#]U4e!tOOi2Q2n!#|O$Q!x'P!#^'~!#^'{R2l!$$k$Rf!#^'&BO1S4fQ2CQ2DQ!$h,'!$gnP3XQ1rQ!$f@34!$6a3!$e_@2L!#_Za\Q!#_Z7!#\e1!#_Z~!tU-!#_Z3!$\C2!#EO~!tU,!#_Z3j!tU3!#9L~!tU+!#_Z3k!#4MS!#_ZQ!tF$!#_Z4l!#4MS!#_ZZ!tO%!#_Z3!$:0~!$:0l!u4&!#_Z3n!w}U!vTW!#_Z3o!vTT!#JNZ!tO%!#_Z3p!tOT!#_Z~!#_Zi!ub%!#_Z3q!#3%~!#3%:!#_Z4r!z&~!z&-!#_Z3s!z&~!z&7!#_Z3t!z&~B!#QRl!u4%!#_Z3u!w}U!vTW!#_Z3v!vTT!#JNZ!tO%!#_Z3w!tOT!#_Z~!#_Z~!#_Z;!v8%!#_Z3!#^<1!#A1~!#A1+!#_Z4y!#5-~!#5-;!#_Z3z!#5-~!#5-+!#_Z3{!#5-~!#5-5!#_Z3|!#5-~!#5-q!#_Z4}!#5-~!#5-'!#_Z4~!#5-~!#5-4!#_Z350!#5-~!#5-SP!#A1m!#_Z351!#3%~!#3%:!#_Z352!z&~!z&-!#_Z253!z&~!z&7!#_Z254!z&~B!#_Zl!u4%!#_Z255!w}T!vTX!#_Z25!$KnTP!#8$^!#_Z357!tOT!#_T~!#_T~!#^x$!$=ucaQ!#]A65!$My3!#]A~!tU+!#]A259!tU3!#C6~!tU+!#]A25:!tU3!#73~!tU+!#]A25;!~4T!#C6Q!tF$!#]A35!$P;~!$P;/!tO&!#]A25=!tOT!#C6~!#C6;!u4%!#]A25>!w}U!vTW!#]A25?!vTT!#<2Z!tO%!#]A25@!tOT!#C6~!#C6i!ub%!#]A25A!#3%~!#3%:!#]A35B!z&~!z&-!#]A25C!z&~!z&7!#]A25D!z&~!#C6m!u4%!#]A25E!w}T!vTX!#]A25F!vTTP!#8$_!#]A25G!tOT!#C6~!#C6P!#B`$!#]Ac!v8%!#]A25!$X$~!$X$6!tU%!#]A25I!#5-~!#5-;!#]A25J!#5-~!#5-+!#]A25K!#5-~!#5-5!#]A25L!#5-~!#5-q!#]A35M!#5-~!#5-'!#]A35N!#5-~!#5-4!#]A4O!#5-~!#5-SR!#A1m!#]A4P!#3%~!#3%:!#]A4Q!z&~!z&-!#]A3R!z&~!z&7!#]A3S!z&~!yT-!#3%h!#]A3!$X$~!tF-!#]A3!$X$TR!w}+!#S\U!#]A4!%T|QS2n!%K>$S!x'P!$>K~!$>K~!$>KMT2l!%OZ$T!wg$1JQ28O1S5WQ29Q2:Q!&+@'!&+6?3SQ1nQ!&&#3!&%FA2B!$?XO!t3&!%~P2!$?6p!t3&!%{82!#`Qp!t3&!%wx2!#E|p!t3&!$?W3!#9Wo!t3&!$1[T!%$z,!%gY%2zQ2{O1Q!%oJ%Q2}Q!%o9%!%m3X9Q!%n:+pO2S5X!%m3&5Y!%m3+DO8Q3EQ3F!{w$:!s+$;!s+$<!{}$=!s+$!%iM,3G!su&ZQ!%h_Iq!%h_+q!%h_4q!%h_BS5[fYfC!%hb$!th$?S5\!s/$!%eQ%!wfD3!#B0T!%^A7!tE&!%^7&5]!tHE!$hQT!$@w~!$@w%!tj&!%ckT!uhG!%bMTJ!w2>!%RG&5^!tHE!$S{T!$@+~!$@+W!u@&g!#4c~!#4c%!%_9U!xmGk!xm]!xRGm!xR~B!#l<Z!tj&!%\uT!uhG!%\1TM!|^>!%;M&5_!tHE!$B`T!$=a~!$=a~!$=a%!un&w!#?~~!#?~%!%YO~!t3,{!~Ax}!~A~nQ!%W3U!~A~!~A1!%VGU!uhG4!~A]!}~F!%ToU!#vI~!#vIW!u@&8!|C~!|C'!%S?U!xRG<!xR~nQ!%QgU!#fi~!#fi%!tj&!%P{T!uhG!%P7TP!#44NE!t,T!$7s~!$7s~!$7sW!vD&!%NH~!t3+H!#<~~!#<~%!%M\~!t3,!#t8T!#U~~!#U~4sO2S5`!#U~'a!#U~a!su$b!#U~Jt!#U~+t!#U~4t!#U~DcfYf;!#U~0d!s/$!#T_%!wfE!#wXT!#Qr8!tE%!#Qr'e!tHE!#wQT!#A'~!#A'0!#w/T!uhGN!#;W\!w26!#LF%!tEEO!#;o~!#AC~!#AC3P!#4`~!#4`&Q!#4`~!#4`_A!#4U'f!#4UaIO2S5g!#4UJv!#4U+v!#4U4v!#4UDhfYf3!#4U-!#33-!wXER!|F]1Q!sy$PO2S5i!t8ES!|9~B!#E&aT!zV~!zV<g00^WS5j!zrU5`!&YV05kO6!zt^1sf0O2S5lQ1X!zs%!z|BP!z:&mfYf7!z:%S5n!z=%S5o!s/$!#6AK!#{DTP!#7`7o!{_Q!#jiT!$=E~!$=E~!$=E%!un&!%Sr~!t3+X!#9C~!#9C&Y!#9C~!#9C;!}fXX!}f2p!}fVS5q!}i-p!}i%r!}iAS5sf0Q5hfYf?!}^'t!}^'u!|?QZ!#B@iqQ!tc%m!tc/v!tc'w!s/$!#g~'x!tfE[!#9N~!#9Na!%UjT!uhG]!#60iw!xo/S5y!tHE^!#63~!#63SR!#Fm]_!#4P~!#4P&`!#4P^Q!}W&!#<7Ka!y,]!xjGb!xj~B!$=2Z!tj&!%S_T!uhG!#~@TR!|v>!#V5Ke!tET!$<6~!$<6~!$<6P!$;Z$!%RwQ!vr&!%RU~!t3+!%R3~!t3+!%Qi~!t3+j!#5t~!#5t&k!#5t^!#CF~!#CF33;!#CF1z!#CFW{!#CF,l!#CF$|!#CFB}f0Q5cfYfG!#Aa&~!t%$?S60!#3]P!%SlT!#bl7!tE&!#>t&61!tHE!$04~!$04a!%SCU!uhG!%RyTM!w2>!#G4&62!tHE!%RrT!#bo~!#bo^q!#42~!#42&!$GQ_Q5{Q!}W%h!}W-63!}W'!&j;065!t]Es!yNi!tf+m!tf/6!tf'7!yl18!tfE!$6z~B!#Mza!%R:T!uhG!%QpT!#Mz7!w2&!xr+9!tHE!%QiT!#]/~!#]/~!#]/0x!#@g~!#@g&!$;-~!$;-&!%P[U!~zG{!~z]!{WG|!~A~!~Ac}!~Ax~!~A]!}~F!%NaU!#Xz~!#Xz]!%N?~!t3,2!#<x_!#<Z%!#:r':!t?E3!xm~nQ!%MLU!#X}~!#X}/!%M&U!uhG!$C_TR!#;y=!$]m&6;!tHE!%LYT!#Y$~!#Y$~!#XR%!$;dV!%L7~!t3,9!#=\~!#=\%!%KK~!t3,!%K%T!#P$E5!$HG]!#OeE!%J=U!#=\~!#=\/!%IsU!uhG?!#7m]!wvF@!#=\~!#=\~!#=\3A!|C~!|C+!%HCT!#=AFC!#=A~Q!%GWU!#=A~!#=A0E!#=AwF!#=A\!#<~FG!#<~~!#<~~!#<P'!#QyW5!$P%~!$P%&5!$P%~!$P%&!%E;U!}~GK!}~~nQ!%DOU!}~~!}~2M!}~xN!}~~nQ!%CAU!}~~!}P'!#;CW!$Kd~!$Kd&!%BUU!#[>E!%B3U!xRPS!xR~!w|-!|CX!$G}T!uhG!$D_T!u:&!#Q^7!%1lJ!%@sRU2n!'n4$U!w5P!%AI~!%AI~!%AIy!sT$F!x,$1JQ1|O1Q1}Q1~Q!+K_'!+KH?3XQ1nQ!+I,3!+HLA28!%BMP\Q!%BM~!%BM%!t3%!%BM~!t3+!%BM~!t3+!%BM~!t3+!%BM~!t3+!%BM~!%BM<5z!+0|B!$/P:?!$-{-CO8S6<!$/$I6=!t}&5|Q3I!$-y,!++C&6>!$/&56?f0Q5[!#zi+!t$$?S6@!s/$!#7#E!w-$!%Amj!tE&!#b~'A!tHE!%Am~!%Am\!tj%!%AmT!uhG!%Ami!w2&!#|,'B!tHE!%Am~!%Am~!%Am-!u@%g!#4'~!#4'%!%AmU!xmG!%Am]!xRG!$8_~!$8_\!tj%!%AmT!uhG!%Ami!|^&!#u}'C!tHE!%Am~!%Am~!%Am\!un%w!#?F~!#?F%!%Am~!t3,{!~Ax}!~A~!%Am~!%Am_!tj%2!~Aw!%Am^!}~F!%Am~!%Am~!%Am/!u@%8!|C~!|C'!%AmU!xRG<!xR~!%Am~!%Am_!tj%!%AmT!uhG!%Am]!wvG!%Am~!%Am~!%Am~!%Am-!vD%!%Am~!t3+H!#<~~!#<~%!%Am~!t3,!%Am_Q6=Q6?Q!$Zd+!x9%!$ZdE!tK%!%>Ri!tE&!#NW'E!tHEL!#=h~!#=ha!#qTU!uhF!%>Ri!w2&!$q~E!tE%O!#>$~!#>$~!#>$3P!}E~!}E+Q!}Ef!$ZR+F!{~1G!tNER!y<j!tW%!$ZC'H!yK/S6I!tWES!#>|~!#>|a!#rhU!uhF!%8Ii!w2&!xc+J!tHE!%8L~!%8L~!%8L\!un%W!#=\~!#=\&X!#3=~!#3=&!%8LT!~kG!%5;]!{WG[!~A~!~Ac\!~Ax!%4Z]!}~G!%4?~!%4?~!%4?-!u@%_!|C~!|C+!%4?`!#<K%!#A?Ka!xj~!%4?~!%4?_!tj%!%4?T!uhG!%4?i!#;v%!#KzK!%4?~!%4?~!%4?~!%4?\!vr%!%4?~!t3+!%4?~!t3+!%4?~!t3+j!#5t~!#5t&!%4?~!%4?=p!$'T'!$'OLK!$'O&rQ!$':8L!%3>&?!$':0M!~YQ!%3;j!tE%!#Hp'N!tHE!#yZ~!#yZa!%3;V!uhF!%3;j!w2%!#=<K!%38~!%38~!%38-!u@%q!#3'~!#3'&!%38`6KQ6LQ!%Yz&!{{/!tHE!%2{i!tQ&!%Yh&6O!yE/S6!#9ME!%2l~!%2l\!tj%!%2lU!uhF!%2ljO!x`Q!%2i~!%2i~!%2i\!un%x!#?9~!#?9&!$+&~!$+&&!%2iU!#?9gk!#?9UQ!#?9&l!#?99R!%@x&7!%yeV!v-%{!#4riQQ6RQ!%sy&!s+$!#;6K|!#4l~!#4la!%5?T!%|h@!s|%~!#4lg!%Sxr5f!$KN,!zeK!zb'g!$KC+!zk7!%Fz&3!zh\!%7e~!%7e~!%7e/!u@%1!#5?~!#5?%!%7e`!yqta!yqVS6S!yt'b!ytAS6T!#5a&;!yw4!#46J!%9v^!#5a/SQ!t]%m!&?V36U!{Y/S6V!tcE!%:T~!%:T\!tj%!%:TU!uhF!%:Tj!w2%!#S_J!%:Q~!%:Q~!%:Q~!%:Q/!vD%!%:Q~!t3+9!#ED~!#ED%!%:Q~!t3,;!#7'~!#7'SY!#7'WW!#7'&Z!#7'BX!#]y&!&||06Y!s/$!#5L'!xpF<!#Eli!tH%!#SQ'[!tHE=!#Ec~!#Ec`!%=FV!uhF!%=F^!x9F@!#C=~!#C=~!#C=3A!#38~!#38&B!#38^Q6WQ!}<%h!}<5!&x/06]!tZEC!#AGi!tc'm!tc5^!~y1_!tcED!#AG~!#AGa!%>ZU!uhFF!#AGi!w2%!$pu'`!tHE!%>u~!%>u~!%>u\!un%!$M1~!$M1&5!$M1~!$M1&!%>uV!~wF!%>u^!{WFL!~A~!~AcM!~Ax!%>u^!}~F!%>u~!%>u~!%>u-!u@%!$L/~!$L/&5!$L/a!'?@/!t<ER!xj~!%?5~!%?5_!tj%!$KKU!uhF!%?5j!#;v$!%/4J5!$KHT!%?/~!%?/~!%?/~!%>Y$!'XnRaQ!%=G~!%=G%!t3%!%=G~!t3+!%=G~!t3+!%=G~!t3+!%=G~!t3+!%=G~!%=G=!%<}9=!#Y]Wa!tV&3H!#Y]Bb!%<l&K!#Mb0c!s/$!#IV'!wcE!%<oU!$8[8!tH%!#O+'e!tHE!#6'T!$8[~!$8[&!tj%!%<oU!uhF!%<oTM!w2>!#Tu'f!tHE!$K'T!$8^~!$8^X!u@%g!#3S~!#3S%!%<oV!xmFk!xm]!xRGm!xR~B!#c=[!tj%!%<oU!uhF!%<oT!#Q:+!wvF!$;YT!$7P~!$7P~!$7P&!un%w!#>S~!#>S%!%<T~!t3,{!}~x}!}~~!%<TW!}~~!}~1!%<TV!uhF4!}~~!%<TW!#n=~!#n=X!u@%8!|C~!|C'!%<TV!xRF<!xR~!%<TW!#af~!#af&!tj%@!#44v!%<TU!#[z+!z%F!%<TT!$/2~!$/2~!$/2X!vD%!%<T~!t3+H!#<~~!#<~%!%<T~!t3,!%<TaaQ!#RW$c!#RW4g!s/$!#Q5'h!tZE!+Li]!tc0!tH%!#NK'i!tHEL!#=w~!#=wa!#oBU!uhF!+Kv]!x9GO!#=w~!#=w~!#=w3P!}<~!}<+Q!}<ih!}<5j!{r1k!tZE!+J|]!tc8m!tc5l!~y1m!tcES!#?3~!#?3a!#p>U!uhF!+JL]!wM0!w2%!#b^'n!tHEV!#?N~!#?N~!$,6[!un%W!#=k~!#=k&X!#3U~!#3U&!%<cU!~wFZ!#9%]!{WF[!~A~!~Ac\!~Ax]!~A]!}~G^!}~~!}~UT!#<r]_!|C~!|C+!%<ca!#<W$!#:r'!t?Fa!xm~!%<fW!$,9~!$,9&!tj%!%<fU!uhF!#paTT!#;y=!/6a&6p!tHE!%<iT!$,<~!$,<~!$,<P!$+f$!%<iR!vr%!%<i~!t3+!%<i~!t3+!%<i~!t3+j!#5z~!#5z&!%<iT!#P;F!%:\T!#l++!#RIE!#w+~!#w+a!%:AV!uhF!%:AT!#U3O!%:%T!#U3~!#U3^q!|C~!|C+!$4vT!#H\Fs!xR^!#ErE!#|X~B!#H\a!%93U!uhF!%93T!#BmO!%8sT!#S\~!#S\~!#S\0x!#;C~!#;C&!$$I~!$$I&!'D^V!}~F{!}~~!%6EW!}~~!}~2}!}~x~!}~~!%3wW!#S\~!#S\]!%3w~!t3,!$,uU!s|F3!xR~!%0mW!#SA~!#SA/!%0mV!uhF!$0_T!#SA'!#R~E!%0UU!#R~~!#R~~!#RP%!$$IV!%0U~!t3,9!#<~~!#<~%!%0U~!t3,!'D$U!#MRD5!$5+^!#MRD!%,`U!#<~~!#<~/!%,`V!uhF?!#7R\!$'\5!%=PE!tE%@!#=>~!#=>~!#=>3A!|[~!|[+B!#=>wC!#=>~!%+dV!#=>~!#=>0E!#=>wF!#=>~!%+IV!#=>~!#=>P!#<h$!#Q[W5!$<~~!$<~&5!$<~~!$<~&!%+IV!s|FK!}~~!%+IW!}~~!}~2M!}~xN!}~~!%+IW!}~~!}P'!#;CW!$<,~!$<,&!%+Ib!#~9$!#@$KR!xj~!%+IWU!x<W!|[X!$;1U!uhF!$;1T!u:&!#~67!&}R$A!tEE!'DXQV2n!07P$V!w5P!'E-~!'E-~!'E-~!'E-K!0x#%!0v2+3g00_;f6!$~ifg00`NS6q!+E?U!,%o$=O2!+EG06rQ3B!0E8+Q6r!+lRP;Q1>!1$i$<!0DX$2S6s!%q,71?f9Q1CO2f9f8O!&_=%i2W!/]S$!+?v$Wi2X!s6%!vl%XO2O6!0}S+6O!0}S$a2!vm1!%&UX!ve:6r!0IQBQ3@g00b:!vv-AO2Q16O3!0I%'S6t!vr,t!vrC!sj$DQ1;Q6s!12#%CO2!0O[/=f0!vW$2!vW%!vM%!vC/R!1+&$!#3I$LQ1M!1/9+3!~o%O1O!/]T$2!#39$3!{+'101f0O!w9%!t-%!1/d+g00b]Q1M!10m+!st%O1ei2Y1W!sw$Yi2Z2HX!s2$Zi2[2R!s2%[!s+$0i2\1m!s1$\o").
Qed.

Lemma junk_CB4 : forall (m : mem) a, wr_at psegs m a 4 -> (a + 4 <= AddrP.img_lo \/ AddrP.img_hi <= a) ->
  exists bs : list byte, rw_cells psegs m a [CB 4 bs].
Proof.
  intros m a W OUT. pose proof W as (A0 & AN & WV).
  assert (G : forall i, 0 <= i < 4 -> exists b, mrd psegs m (wa (a + i)) = Some b).
  { intros i Hi. pose proof (out_byte_rd m (a + i) ltac:(lia) ltac:(lia) (WV i Hi)) as R.
    destruct (mrd psegs m (wa (a + i))) as [b|]; [exists b; reflexivity | contradiction]. }
  destruct (G 0 ltac:(lia)) as (b0 & E0). destruct (G 1 ltac:(lia)) as (b1 & E1).
  destruct (G 2 ltac:(lia)) as (b2 & E2). destruct (G 3 ltac:(lia)) as (b3 & E3).
  exists [b0; b1; b2; b3].
  split; [|exact W].
  split; [cbn [cells_wf cell_wf length]; split; [reflexivity | exact I]|].
  cbn [cells_bytes cbytes app].
  split; [exact A0|]. split; [cbn [length]; lia|].
  intros i Hi. cbn [length] in Hi.
  destruct i as [|[|[|[|i]]]]; [exact E0 | exact E1 | exact E2 | exact E3 | lia].
Qed.

(** the stream's write set misses any range inside the free stack *)
Lemma dr_apart_disj : forall L pv ds lo (sp : word) a n, ZdStmt2DP.stk_apart L pv ds lo sp ->
  lo <= a -> a + n <= bv_unsigned sp -> disjoint_from (ZdStmt2DP.strm_ivls L pv ds) a n.
Proof.
  intros L pv ds lo sp a n SA H1 H2. unfold ZdStmt2DP.stk_apart in SA.
  induction SA as [|[x y] W Hxy _ IH]; cbn [disjoint_from]; [exact I|]. cbn [fst snd] in Hxy. split; [lia | exact IH].
Qed.

Lemma disj_app : forall W1 W2 a n, disjoint_from W1 a n -> disjoint_from W2 a n -> disjoint_from (W1 ++ W2) a n.
Proof.
  intros W1 W2 a n. induction W1 as [|[x y] W1 IH]; cbn [app disjoint_from]; [tauto|].
  intros [H1 H2] H3. split; [exact H1 | exact (IH H2 H3)].
Qed.

(** the write set depends on the block ids only *)
Lemma strm_ivls_blks : forall L pv ds ds', ds_self_blk ds' = ds_self_blk ds -> ds_window_blk ds' = ds_window_blk ds ->
  ds_prev_blk ds' = ds_prev_blk ds -> ds_head_blk ds' = ds_head_blk ds -> ds_pending_buf_blk ds' = ds_pending_buf_blk ds ->
  ZdStmt2DP.strm_ivls L pv ds' = ZdStmt2DP.strm_ivls L pv ds.
Proof.
  intros L pv ds ds' E1 E2 E3 E4 E5. unfold ZdStmt2DP.strm_ivls, LibInvD.def_blks. rewrite E1, E2, E3, E4, E5. reflexivity.
Qed.

(* ===================================================================== *)
(** ** deflateReset_stmtP *)

(** a disjunction kept out of lia's sight (lia case-splits every disjunction in the context); [dlia] opens them, after a
    [clear -] that keeps the few a goal needs *)
Definition dr_hide (P : Prop) : Prop := P.
(* r14: the outside-image facts keep r9's positivity, made explicit before they are hidden *)
Local Ltac hide_disj :=
  repeat match goal with H : (0 < ?X /\ ?A) \/ ?B |- _ =>
           let P := fresh "POS" in
           assert (P : 0 < X /\ dr_hide ((0 < X /\ A) \/ B)) by (split; [clear - H; lia| exact H]);
           clear H; rename P into H end;
  repeat match goal with H : ?A \/ ?B |- _ => change (dr_hide (A \/ B)) in H end.
Local Ltac dlia := try unfold dr_hide in *; lia.

(** a field's E1 cell as the walk's C4 *)
Local Ltac rw4 F WS S := apply cell_rw_C4 with (S := S) in F; [|exact WS|lia|unfold DS6p.ds6p_SIZE; lia|lia].

Section Reset2.
  Context {rc : runConstT}.
  Hypothesis CK : forall (F : bvmap 5 word) (fc : bv 32), @CkStmtDP.ck_libDP (OP.mkFP F fc).

  (** from + 0x18 with Z_OK: lm_init inline (dr_lm1, memset, dr_lm2) and the epilogue, srep_def moved to lm_init *)
  Lemma dr_lm_part : forall (L : N -> option block) (HA : Z -> option Z) (m1 : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' : word)
      (lo pv : Z) (z1 : zstrm) (ds1 : deflate_state),
    srep_def0 m1 L HA pv z1 ds1 -> mem_inv psegs m1 -> stk psegs m1 lo (bv_unsigned sp + -32) -> lo + 32 <= bv_unsigned sp ->
    rw_cells psegs m1 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra] -> frm0 fc ->
    ZdStmt2DP.stk_apart L pv ds1 lo sp ->
    ro_cells psegs m1 AddrP.d_configuration_table [CB 160 cfg_tab_bytes] ->
    (* zlib 1.4 (                 ; STATEMENT CHANGES: the frame holds s2 (ZdReset2RawP.dr_entry, a code fact) and the
       model row is Api14.lm_init14, the lead's 1.4 row) *)
    evt psegs (ZdStmt2DP.zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (ZdStmt2DP.strm_ivls L pv ds1) m1 0
                 (fun m' => srep_def0 m' L HA pv z1 (lm_init14 ds1)))
      (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 pv) s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrP.f_deflateReset + 0x1c))) fc None m1 (seg_rom psegs)).
  Proof.
    intros until ds1. intros SR MI1 ST1 LOSP FR1 FRM SA CT1.
    destruct SR as (S & p & gh & SAt). pose proof SAt as SAt0.
    destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
    pose proof ZS as ZS0. unfold zsrep, zsrep_hz in ZS.
    destruct ZS as (ZST & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & PV8 & PVH).
    pose proof (proj1 ST1) as LO0.
    pose proof (stk_apart_ranges L pv ds1 S p lo sp BLK SA) as (PVS & SS & WS0 & PS0 & HS0 & BS0).
    destruct (strm_ivls_explicit L pv ds1 S p BLK)
      as (bs & bw & bp & bh & bb & ER & ES & ES' & EWp & EW' & EPp & EP' & EHp & EH' & EBp & EB').
    pose proof (dsk_apart_all pv S p ds1 APt) as AP. cbv zeta in AP.
    destruct AP as (A_zs & A_zw & A_zp & A_zh & A_zb & A_sw & A_sp & A_sh & A_sb & A_wp & A_wh & A_wb & A_ph & A_pb & A_hb).
    pose proof DIv as (WRR & LVR & BVR & BBR & POR & POP & STR0 & LAR & SLR & PM2 & HM2 & IS & SU & IW & WU & IP & PU & IH & HU
                       & IB & BU & HWR).
    pose proof DZ as (WBR & HBR & EWS & EWM & EHS & EHM & EHSh & ELB & EWSz & EWL & EPL & EHL & EBL & EPBS).
    destruct WRb as (WS1 & WW1 & WP1 & WH1 & WB1 & WZ1).
    unfold DS6p.ds6p_SIZE in *. hide_disj.
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2^64) in SPR.
    assert (WSR : 2^9 <= ds_w_size ds1 <= 2^15) by (rewrite EWS; split; apply Z.pow_le_mono_r; lia).
    assert (HSR : 2^8 <= ds_hash_size ds1 <= 2^16) by (rewrite EHS; split; apply Z.pow_le_mono_r; lia).
    (* the cells dr_lm1 reads and writes, at m1 *)
    pose proof (DS6p.ds6p_w_size _ _ _ _ SC) as CW. pose proof (DS6p.ds6p_hash_size _ _ _ _ SC) as CH.
    pose proof (DS6p.ds6p_head _ _ _ _ SC) as CHD. pose proof (DS6p.ds6p_level _ _ _ _ SC) as CLV.
    pose proof (DSLayout.dsl_window_size DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc
                  _ _ _ _ SC) as CWS.
    cbn [ds_w_size ds_hash_size ds_window_size ds_level set_gzhead] in CW, CH, CWS, CLV.
    unfold DPImg.psegs in CW, CH, CHD, CWS, CLV.
    apply CellBridge.cell_ro_cells_C4 in CW; [|lia|lia]. apply CellBridge.cell_ro_cells_C4 in CH; [|lia|lia].
    apply CellBridge.cell_ro_cells_C8 in CHD; [|lia|lia]. apply CellBridge.cell_ro_cells_C4 in CLV; [|lia|lia].
    apply cell_rw_C8 with (S := S) in CWS; [|exact WS1|lia|unfold DS6p.ds6p_SIZE; lia|lia].
    unfold DS6p.ds6p_headA, MemRel.cells, DPImg.psegs in HD.
    assert (CHL : rw_cells psegs m1 (DSLayout.p_head p + 2 * (ds_hash_size ds1 - 1))
                    [C2 (Z_to_bv 64 (arr_get (ds_head ds1) (ds_hash_size ds1 - 1)))]).
    { eapply cell_rw_C2_in; [apply HD; lia | exact WH1 | lia | lia | lia]. }
    (* + 0x18 .. memset *)
    eapply (dr_lm1 _ m1 F fc gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra'
              (bv_unsigned sp + -32) pv S (ds_w_size ds1) (ds_hash_size ds1) (DSLayout.p_head p)
              _ _ MI1 PV0 PVH PV8 S0 SH S8 ltac:(lia) ltac:(lia) ltac:(lia) HM2 ltac:(lia)
              ltac:(clear - A_sh EHL; dlia) (proj1 ZST) CW CH CHD CWS CHL).
    intros m2 a3' a4' a5' MI2 MU2 WM2 CWS2 CHL2.
    (* memset(head, 0, 2 * (hash_size - 1)): head[0 .. hash_size - 2] as one byte block *)
    assert (HDP : MemRel.cells psegs m2 (DSLayout.p_head p) 2 2 (ds_hash_size ds1 - 1) (arr_get (ds_head ds1))).
    { intros i Hi. eapply cell_munch; [apply HD; clear - Hi EHL; lia | exact MU2 | clear - IH Hi; lia | clear - HU Hi EHL; lia |].
      cbn [disjoint_from]. clear - Hi A_sh EHL IH HU HSR. repeat split; dlia. }
    assert (HCB : rw_cells psegs m2 (bv_unsigned (Z_to_bv 64 (DSLayout.p_head p)))
                    [CB (Z.to_nat (bv_unsigned (Z_to_bv 64 (2 * (ds_hash_size ds1 - 1)))))
                        (u16_bytes (arr_get (ds_head ds1)) (Z.to_nat (ds_hash_size ds1 - 1)))]).
    { rewrite !unsigned_lit by lia. apply cells2_CB; [exact HDP | lia | lia | lia |].
      eapply wr_at_sub; [eapply wr_at_transport; [exact WH1 | exact WM2] | lia ..]. }
    eapply evt_cut; [eapply F_memset.memset_spec; [exact HCB | exact MI2] |].
    intros ms3 (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & m3 & E3 & MU3 & WM3 & MI3 & CB3).
    subst ms3. rewrite !unsigned_lit in MU3, CB3 by lia. change (0 mod 256) with 0 in CB3.
    rewrite ret_pc_even by (first [lia | reflexivity]).
    (* m1 -> m3 in one write set *)
    assert (MU13 : munch [(S + 104, S + 112);
                          (DSLayout.p_head p + 2 * (ds_hash_size ds1 - 1), DSLayout.p_head p + 2 * ds_hash_size ds1);
                          (DSLayout.p_head p, DSLayout.p_head p + 2 * (ds_hash_size ds1 - 1))] m1 m3).
    { apply (munch_trans _ m1 m2 m3).
      - eapply munch_weaken; [|exact MU2]. intros x Hx. cbn [outside] in Hx |- *. tauto.
      - eapply munch_weaken; [|exact MU3]. intros x Hx. cbn [outside] in Hx |- *. tauto. }
    pose proof (wmono_trans psegs m1 m2 m3 WM2 WM3) as WM13.
    pose proof (rw_cells_transport psegs _ m1 m3 _ _ FR1 MU13 WM13
                  ltac:(cbn [disjoint_from]; simpl_sizes; clear - SS HS0 EHL LOSP SPR HSR; repeat split; dlia)) as FR3.
    assert (ST3 : stk psegs m3 lo (bv_unsigned sp + -32)).
    { eapply stk_transport_disjoint; [exact ST1 | exact MU13 | exact WM13 |].
      cbn [disjoint_from]. clear - SS HS0 EHL LOSP HSR. repeat split; dlia. }
    pose proof (ro_cells_transport psegs _ m1 m3 _ _ CLV MU13
                  ltac:(cbn [disjoint_from]; simpl_sizes; clear - A_sh EHL S0 SH HSR; repeat split; dlia)) as CLV3.
    pose proof (ro_cells_transport psegs _ m1 m3 _ _ CT1 MU13
                  ltac:(cbn [disjoint_from]; simpl_sizes; clear - IS IH HSR EHL; repeat split; dlia)) as CT3.
    pose proof (wr_at_transport psegs m1 m3 _ _ WS1 WM13) as WS3.
    (* the eleven fields dr_lm2 stores, at m3 *)
    pose proof (DS6p.ds6p_insert _ _ _ _ SC) as F1. pose proof (DS6p.ds6p_lookahead _ _ _ _ SC) as F2.
    pose proof (DS6p.ds6p_prev_length _ _ _ _ SC) as F3. pose proof (DS6p.ds6p_max_chain_length _ _ _ _ SC) as F4.
    pose proof (DS6p.ds6p_max_lazy_match _ _ _ _ SC) as F5. pose proof (DS6p.ds6p_good_match _ _ _ _ SC) as F6.
    pose proof (DS6p.ds6p_nice_match _ _ _ _ SC) as F7. pose proof (DS6p.ds6p_ins_h _ _ _ _ SC) as F8.
    pose proof (DS6p.ds6p_block_start _ _ _ _ SC) as F9. pose proof (DS6p.ds6p_match_length _ _ _ _ SC) as F10.
    pose proof (DS6p.ds6p_match_available _ _ _ _ SC) as F11. pose proof (DS6p.ds6p_strstart _ _ _ _ SC) as F12.
    (* zlib 1.4: matches (the layout's field 54 at 5928) is stored too *)
    pose proof (MemRel.fields_nth DPImg.psegs m1 S _ _ 54 5928 4%nat _ SC eq_refl eq_refl) as F13.
    cbn [ds_matches set_gzhead] in F13.
    unfold DPImg.psegs in F1, F2, F3, F4, F5, F6, F7, F8, F9, F10, F11, F12, F13.
    assert (FS : forall o w v, MemRel.cell psegs m1 (S + o) w v -> 128 <= o -> o + Z.of_nat w <= 5968 ->
                   MemRel.cell psegs m3 (S + o) w v).
    { intros o w v C Ho Hw. eapply cell_munch; [exact C | exact MU13 | clear - S0 Ho; lia | clear - SH Hw Ho; lia |].
      cbn [disjoint_from]. clear - A_sh EHL S0 SH HSR Ho Hw. repeat split; dlia. }
    apply FS in F1; [|lia|lia]. apply FS in F2; [|lia|lia]. apply FS in F3; [|lia|lia]. apply FS in F4; [|lia|lia].
    apply FS in F5; [|lia|lia]. apply FS in F6; [|lia|lia]. apply FS in F7; [|lia|lia]. apply FS in F8; [|lia|lia].
    apply FS in F9; [|lia|lia]. apply FS in F10; [|lia|lia]. apply FS in F11; [|lia|lia]. apply FS in F12; [|lia|lia].
    apply FS in F13; [|lia|lia].
    rw4 F2 WS3 S. rw4 F3 WS3 S. rw4 F4 WS3 S. rw4 F5 WS3 S. rw4 F6 WS3 S. rw4 F7 WS3 S. rw4 F8 WS3 S.
    rw4 F10 WS3 S.
    (* zlib 1.4 (plain image): matches and insert as the one 8-byte block `sd zero,0(s2)` writes *)
    replace (S + 5932) with (S + 5928 + 4) in F1 by lia.
    pose proof (two_C4_CB8 m3 (S + 5928) _ _ F13 F1 ltac:(eapply wr_at_sub; [exact WS3 | lia ..]) ltac:(lia) ltac:(lia))
      as F131.
    (* zlib 1.4: slid's 4 bytes at S + 5960 (junk in the layout): some bytes, writable, outside the image *)
    assert (WSL : wr_at psegs m3 (S + 5960) 4) by (eapply wr_at_sub; [exact WS3 | lia ..]).
    destruct (junk_CB4 m3 (S + 5960) WSL ltac:(clear - IS; dlia)) as (jsl & HSL).
    apply cell_rw_C8 with (S := S) in F9; [|exact WS3|lia|unfold DS6p.ds6p_SIZE; lia|lia].
    replace (S + 172) with (S + 168 + 4) in F12 by lia.
    pose proof (two_C4_CB8 m3 (S + 168) _ _ F11 F12 ltac:(eapply wr_at_sub; [exact WS3 | lia ..]) ltac:(lia) ltac:(lia))
      as F1112.
    (* + 0x6c .. the return *)
    eapply evt_mono.
    { eapply (dr_lm2 m3 F fc ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (DSLayout.p_head p)) b1 b2 b3 b4 b5 b6 b7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' lo S (ds_level ds1)
                _ _ _ _ _ _ _ _ _ _ jsl _ MI3 ST3 LOSP FR3 S0 SH S8 ltac:(clear - SS; dlia)
                ltac:(clear - IS; dlia) CLV3 ltac:(lia) CT3
                F131 HSL F2 F3 F4 F5 F6 F7 F8 F9 F10 F1112). }
    intros ms' P4. unfold dr_lm2_post in P4.
    destruct P4 as (c1 & c2 & c3 & c4 & c5 & c6 & c7 & m4 & E4 & MU4 & WM4 & MI4 & ST4
                    & GMI & GSL & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11).
    (* m1 -> m4 in one write set *)
    assert (MU14 : munch [(S + 104, S + 112);
                          (DSLayout.p_head p + 2 * (ds_hash_size ds1 - 1), DSLayout.p_head p + 2 * ds_hash_size ds1);
                          (DSLayout.p_head p, DSLayout.p_head p + 2 * (ds_hash_size ds1 - 1));
                          (S + 128, S + 132); (S + 152, S + 156); (S + 152, S + 164); (S + 168, S + 176);
                          (S + 180, S + 196); (S + 204, S + 212); (S + 5928, S + 5936); (S + 5960, S + 5964)] m1 m4).
    { apply (munch_trans _ m1 m3 m4).
      - eapply munch_weaken; [|exact MU13]. intros x Hx. cbn [outside] in Hx |- *. first [subo Hx | tauto].
      - eapply munch_weaken; [|exact MU4]. intros x Hx. cbn [outside] in Hx |- *. first [subo Hx | tauto]. }
    pose proof (wmono_trans psegs m1 m3 m4 WM13 WM4) as WM14.
    unfold ZdStmt2DP.zd_ret. exists t0', t1', t2', c1, c2, c3, c4, c5, c6, c7, t3', t4', t5', t6', fc, m4.
    split; [exact E4|]. split; [exact FRM|]. split; [lia|].
    split.
    { eapply munch_weaken; [|exact MU14]. rewrite ER. intros xa Hx. cbn [app outside] in Hx |- *.
      destruct Hx as (_ & H2 & _ & _ & H5 & _ & _ & _).
      clear - H2 H5 ES ES' EHp EH' EHL HSR. unfold HOOK_HDR in *. repeat split; dlia. }
    split; [exact WM14|]. split; [exact MI4|]. split; [exact ST4|].
    (* srep_def at lm_init ds1 *)
    (* the stored fields as E1 cells at m4 *)
    pose proof (rw_cells_transport psegs _ m2 m3 _ _ CWS2 MU3 WM3
                  ltac:(cbn [disjoint_from]; simpl_sizes; clear - A_sh EHL S0 SH HSR; repeat split; dlia)) as CWS3.
    pose proof (rw_cells_transport psegs _ m3 m4 _ _ CWS3 MU4 WM4
                  ltac:(cbn [disjoint_from]; simpl_sizes; clear - S0; repeat split; dlia)) as CWS4.
    apply rw_C8_cell in CWS4. apply rw_C4_cell in GSL, G2, G3, G4, G5, G6, G7, G8, G10. apply rw_C8_cell in G9.
    apply C8z_two_cells in GMI. destruct GMI as (GMT & G1). replace (S + 5928 + 4) with (S + 5932) in G1 by lia.
    apply C8z_two_cells in G11. destruct G11 as (G11 & G12). replace (S + 168 + 4) with (S + 172) in G12 by lia.
    pose proof (rw_cells_transport psegs _ m2 m3 _ _ CHL2 MU3 WM3
                  ltac:(cbn [disjoint_from]; simpl_sizes; clear - HSR; repeat split; dlia)) as CHL3.
    pose proof (rw_cells_transport psegs _ m3 m4 _ _ CHL3 MU4 WM4
                  ltac:(cbn [disjoint_from]; simpl_sizes; clear - A_sh EHL S0 SH HSR; repeat split; dlia)) as CHL4.
    pose proof (CB0_cells2 m3 (DSLayout.p_head p) (ds_hash_size ds1 - 1) CB3 ltac:(lia)) as Z3.
    rewrite lm_init14_set. exists S, p, gh.
    eapply (srep_at_upd2 m1 m4 L HA pv z1 z1 ds1 (lm_set14 ds1) S p gh _ SAt0 MU14 WM14).
    - cbn [disjoint_from]. clear - A_sw A_wh EHL HSR. repeat split; dlia.
    - cbn [disjoint_from]. clear - A_sp A_ph EHL HSR. repeat split; dlia.
    - eapply zsrep_munch; [exact ZS0 | exact MU14 | exact WM14 |]. cbn [disjoint_from]. clear - A_zs A_zh EHL HSR.
      repeat split; dlia.
    - (* the scalars: fourteen stored (1.4: matches too), the rest untouched *)
      clear - SC MU14 CWS4 GMT GSL G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 A_sh EHL S0 SH HSR.
      (*                MU14 leaves the struct's gaps [0,104) [112,128) [132,152) [164,168) [176,180) [196,204)
         [212,5928) [5936,5960) [5964,5968) (its two head intervals lie outside the struct: A_sh) *)
      assert (SG0 : 0 <= S) by (clear - S0; lia). assert (SGH : S + 5968 <= 2^64) by (clear - SH; lia).
      (* created least-used first: gap_cell tries the newest gap fact first *)
      gapd MU14 S 5964 5968 ltac:(cbn [disjoint_from]; clear - A_sh EHL S0 SH HSR; repeat split; dlia).
      gapd MU14 S 164 168 ltac:(cbn [disjoint_from]; clear - A_sh EHL S0 SH HSR; repeat split; dlia).
      gapd MU14 S 176 180 ltac:(cbn [disjoint_from]; clear - A_sh EHL S0 SH HSR; repeat split; dlia).
      gapd MU14 S 196 204 ltac:(cbn [disjoint_from]; clear - A_sh EHL S0 SH HSR; repeat split; dlia).
      gapd MU14 S 112 128 ltac:(cbn [disjoint_from]; clear - A_sh EHL S0 SH HSR; repeat split; dlia).
      gapd MU14 S 5936 5960 ltac:(cbn [disjoint_from]; clear - A_sh EHL S0 SH HSR; repeat split; dlia).
      gapd MU14 S 132 152 ltac:(cbn [disjoint_from]; clear - A_sh EHL S0 SH HSR; repeat split; dlia).
      gapd MU14 S 212 5928 ltac:(cbn [disjoint_from]; clear - A_sh EHL S0 SH HSR; repeat split; dlia).
      gapd MU14 S 0 104 ltac:(cbn [disjoint_from]; clear - A_sh EHL S0 SH HSR; repeat split; dlia).
      eapply fields_upd_all_r2; [exact SC |].
      cbn -[MemRel.cell psegs]. repeat match goal with |- _ /\ _ => split end.
      all: first [ exact I | intros C; first [ gap_cell MU14 SG0 SGH C | eapply cell_mod; [eassumption | reflexivity] ] ].
    - change (DS6p.ds6p_arrays m4 S ds1).
      eapply ds6u_arrays_munch; [exact AR | exact MU14 | | lia | lia]. cbn [disjoint_from]. clear - A_sh EHL S0 SH HSR.
      repeat split; dlia.
    - change (DS6p.ds6p_pendA m4 p ds1). unfold DS6p.ds6p_pendA in *.
      eapply arr_munch; [exact PB | exact MU14 | | lia | right; lia | reflexivity].
      rewrite Z.mul_1_l. cbn [disjoint_from]. clear - A_sb A_hb EHL HSR. repeat split; dlia.
    - unfold DS6p.ds6p_headA, MemRel.cells, DPImg.psegs.
      change (ds_head (lm_set14 ds1)) with (arr_fill (arr_set (ds_head ds1) (ds_hash_size ds1 - 1) NIL) 0 (ds_hash_size ds1 - 1) 0).
      rewrite arr_len_fill, arr_len_set. intros i Hi.
      rewrite (clear_head_get (ds_head ds1) (ds_hash_size ds1) i ltac:(lia) ltac:(lia) ltac:(lia)).
      destruct (Z.lt_ge_cases i (ds_hash_size ds1 - 1)) as [Hl|Hg].
      + eapply cell_munch; [apply Z3; lia | exact MU4 | lia | lia |].
        cbn [disjoint_from]. clear - Hi Hl A_sh EHL S0 SH HSR IH HU. repeat split; dlia.
      + replace i with (ds_hash_size ds1 - 1) by lia. exact (rw_C2z_cell m4 _ CHL4).
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - change (ds_head (lm_set14 ds1)) with (arr_fill (arr_set (ds_head ds1) (ds_hash_size ds1 - 1) NIL) 0 (ds_hash_size ds1 - 1) 0).
      rewrite arr_len_fill, arr_len_set. reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - exact (tree_lens_lm14 ds1 TL).
    - unfold dsk_ranges in RG |- *. cbn -[arr_fill arr_set Z.pow]. lia.
    - unfold dsizesP. cbn -[arr_fill arr_set Z.pow]. rewrite arr_len_fill, arr_len_set.
      repeat match goal with |- _ /\ _ => split end; first [assumption | lia].
    - unfold dsk_bytes in DB8 |- *. cbn -[arr_fill arr_set Z.pow]. exact DB8.
    - unfold dsk_inv. cbn -[arr_fill arr_set Z.pow]. rewrite arr_len_fill, arr_len_set.
      repeat match goal with |- _ /\ _ => split end;
        first [assumption | lia | match goal with H : _ /\ dr_hide ?D |- ?D => exact (proj2 H) end].
  Qed.

  Theorem deflateReset_stmtP0_ok : ZdStmt2DP.deflateReset_stmtP srep_def0.
  Proof.
    unfold ZdStmt2DP.deflateReset_stmtP, ZdStmt2DP.zd_pre, ZdStmt2DP.P_DEFLATERESET.
    intros L HA m F fc ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      lo pv z ds SR (MI & ST & LOSP & SP16 & RA2 & FRM) SA URO ATL PVI.
    unfold ZdStmtDP.ZD_STACK_P in LOSP.
    pose proof SR as SR0. destruct SR as (S & p & gh & SAt). pose proof SAt as SAt0.
    destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
    pose proof DIv as (WRR & LVR & BVR & BBR & POR & POP & STR0 & LAR & SLR & PM2 & HM2 & IS & SU & IW & WU & IP & PU & IH & HU
                       & IB & BU & HWR).
    pose proof (stk_apart_ranges L pv ds S p lo sp BLK SA) as (PVS & SS & WS0 & PS0 & HS0 & BS0).
    destruct (strm_ivls_explicit L pv ds S p BLK)
      as (bs & bw & bp & bh & bb & ER & ES & ES' & EWp & EW' & EPp & EP' & EHp & EH' & EBp & EB').
    pose proof (proj1 ST) as LO0. pose proof (@ATOP_lo rc) as AL.
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2^64) in SPR.
    unfold DS6p.ds6p_SIZE in *. hide_disj.
    (* the table, read after deflateResetKeep's stores: none of them reaches .data.rel.ro *)
    pose proof (cfg_tab_cells m URO) as CT.
    assert (DT : forall hi, disjoint_from (ZdStmt2DP.strm_ivls L pv ds ++ [(lo, hi)]) AddrP.d_configuration_table
                              (Z.of_nat (cells_size [CB 160 cfg_tab_bytes]))).
    { (* r14b: the blocks, whole, lie outside the image (dsk_bout) *)
      intros hi. unfold ZdStmt2DP.strm_ivls. cbn [app disjoint_from]. simpl_sizes.
      split; [unfold ZdStmtDP.ZSTRM_SIZE; clear - PVI; dlia|].
      apply disjoint_out_img; [exact (blk_ivls_out L ds S p BLK)| lia| lia|].
      cbn [disjoint_from]. clear - ATL AL. split; [dlia| exact I]. }
    (* the frame, and deflateResetKeep called inside it *)
    eapply (dr_entry _ m F fc ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo pv
              MI ST ltac:(lia)).
    intros m0 MI0 ST0 FR0 MU0 WM0.
    assert (SRm0 : srep_def0 m0 L HA pv z ds).
    { exists S, p, gh. eapply srep_at_munch_off; [exact SAt0 | exact MU0 | exact WM0 | ..].
      all: cbn [disjoint_from]; unfold DS6p.ds6p_SIZE; clear - PVS SS WS0 PS0 HS0 BS0 LOSP; repeat split; dlia. }
    assert (SA0 : ZdStmt2DP.stk_apart L pv ds lo (Z_to_bv 64 (bv_unsigned sp + -32))).
    { eapply stk_apart_mono; [exact SA | rewrite unsigned_lit by lia; lia]. }
    eapply evt_cut.
    { exact (ZdResetP.deflateResetKeep_gen CK L HA m0 F fc (Z_to_bv 64 (addr! (AddrP.f_deflateReset + 0x1c)))
               (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 pv) s1 a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo pv z ds SRm0 MI0
               ltac:(rewrite unsigned_lit by lia; exact ST0) ltac:(rewrite unsigned_lit by lia; lia)
               ltac:(rewrite unsigned_lit by lia; clear - SP16; Z.div_mod_to_equations; lia)
               ltac:(rewrite unsigned_lit by lia; reflexivity) FRM SA0). }
    intros ms1 POST1.
    (* the frame and the table at m1 *)
    assert (CHKd : deflateStateCheck ds = true \/ deflateStateCheck ds = false) by (destruct (deflateStateCheck ds); auto).
    destruct CHKd as [CHK|CHK].
    - (* rejected by deflateResetKeep: its Z_STREAM_ERROR, returned *)
      rewrite (ZdResetP.drk_bad ds z CHK) in POST1. rewrite (dr14_bad ds z CHK). cbv beta iota in POST1 |- *.
      destruct POST1 as (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & fc' & m1
                         & E1 & FRM1 & RCR & MU1 & WM1 & MI1 & ST1 & SR1).
      subst ms1. rewrite ret_pc_even by (first [lia | reflexivity]).
      rewrite unsigned_lit in MU1, ST1 by lia.
      pose proof (rw_cells_transport psegs _ m0 m1 _ _ FR0 MU1 WM1
                    ltac:(apply disj_app; [eapply dr_apart_disj; [exact SA | lia | simpl_sizes; lia]
                                          | cbn [disjoint_from]; simpl_sizes; split; [lia | exact I]])) as FR1.
      eapply evt_mono.
      { eapply (dr_ret_bad m1 F fc' ra sp gp tp t0' t1' t2' s0 s1 b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3' t4' t5' t6' _ _ _ lo _ ST1 ltac:(lia) FR1 RCR); cbn; try unfold Z_STREAM_ERROR; lia. }
      intros ms' (E & ST').
      unfold ZdStmt2DP.zd_ret. exists t0', t1', t2', b1, b2, b3, b4, b5, b6, b7, t3', t4', t5', t6', fc', m1.
      split; [exact E|]. split; [exact FRM1|]. split; [exact RCR|].
      split.
      { apply (munch_trans _ m m0 m1).
        - eapply munch_weaken; [|exact MU0]. rewrite ER. intros x Hx. cbn [app outside] in Hx |- *.
          destruct Hx as (_ & _ & _ & _ & _ & _ & Hl & _). clear - Hl LOSP. split; [lia | exact I].
        - eapply munch_weaken; [|exact MU1]. rewrite ER. intros x Hx. cbn [app outside] in Hx |- *.
          destruct Hx as (H1 & H2 & H3 & H4 & H5 & H6 & Hl & _). clear - H1 H2 H3 H4 H5 H6 Hl LOSP.
          repeat split; first [assumption | lia]. }
      split; [exact (wmono_trans psegs m m0 m1 WM0 WM1)|]. split; [exact MI1|]. split; [exact ST'|].
      exact SR1.
    - (* Z_OK: lm_init *)
      rewrite (ZdResetP.drk_ok ds z CHK) in POST1. rewrite (dr14_ok ds z CHK). cbv beta iota in POST1 |- *.
      destruct POST1 as (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & fc' & m1
                         & E1 & FRM1 & RCR & MU1 & WM1 & MI1 & ST1 & SR1).
      subst ms1. rewrite ret_pc_even by (first [lia | reflexivity]).
      rewrite unsigned_lit in MU1, ST1 by lia.
      destruct (ZdResetP.rk_fin ds z) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                                          & _ & _ & _ & _ & _ & F27 & F28 & F29 & F30 & F31 & _).
      cbv zeta in F27, F28, F29, F30, F31.
      pose proof (strm_ivls_blks L pv ds (ZdResetP.rk_end ds z) F27 F28 F29 F30 F31) as EIV.
      pose proof (rw_cells_transport psegs _ m0 m1 _ _ FR0 MU1 WM1
                    ltac:(apply disj_app; [eapply dr_apart_disj; [exact SA | lia | simpl_sizes; lia]
                                          | cbn [disjoint_from]; simpl_sizes; split; [lia | exact I]])) as FR1.
      pose proof (ro_cells_transport psegs _ m m0 _ _ CT MU0
                    ltac:(cbn [disjoint_from]; simpl_sizes; clear - ATL AL LOSP; split; [lia | exact I])) as CT0.
      pose proof (ro_cells_transport psegs _ m0 m1 _ _ CT0 MU1 (DT _)) as CT1.
      rewrite (lm14_strm (ZdResetP.rk_end ds z)).
      replace (zr_rc (zret_of_cs (ds_strm (ZdResetP.rk_end ds z)) Z_OK)) with 0 by reflexivity.
      remember (ZdResetP.rk_end ds z) as ds1 eqn:Eds1.
      eapply evt_mono.
      { exact (dr_lm_part L HA m1 F fc' ra sp gp tp t0' t1' t2' s0 s1 b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 t3' t4' t5' t6' _ lo pv _ ds1 SR1 MI1 ST1 ltac:(lia) FR1 FRM1
                 ltac:(unfold ZdStmt2DP.stk_apart; rewrite EIV; exact SA) CT1). }
      intros ms' (u0 & u1 & u2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & u3 & u4 & u5 & u6 & fc'' & m4
                  & E4 & FRM4 & RC4 & MU4 & WM4 & MI4 & ST4 & SR4).
      unfold ZdStmt2DP.zd_ret. exists u0, u1, u2, d1, d2, d3, d4, d5, d6, d7, u3, u4, u5, u6, fc'', m4.
      split; [exact E4|]. split; [exact FRM4|]. split; [exact RC4|].
      split.
      { rewrite EIV in MU4. apply (munch_trans _ m m1 m4); [| exact MU4].
        apply (munch_trans _ m m0 m1).
        - eapply munch_weaken; [|exact MU0]. rewrite ER. intros x Hx. cbn [app outside] in Hx |- *.
          destruct Hx as (_ & _ & _ & _ & _ & _ & Hl & _). clear - Hl LOSP. split; [lia | exact I].
        - eapply munch_weaken; [|exact MU1]. rewrite ER. intros x Hx. cbn [app outside] in Hx |- *.
          destruct Hx as (H1 & H2 & H3 & H4 & H5 & H6 & Hl & _). clear - H1 H2 H3 H4 H5 H6 Hl LOSP.
          repeat split; first [assumption | lia]. }
      split; [exact (wmono_trans psegs m m1 m4 (wmono_trans psegs m m0 m1 WM0 WM1) WM4)|].
      split; [exact MI4|]. split; [exact ST4|]. exact SR4.
  Qed.
End Reset2.
