(*                           (                      ; planner               's written             , released by
                     ,                                       ): C5 DUA relabel of the UNREPLAYED 11-15 ASan text (tree
   a1) D17b/D6A/TfA_11.v:         's hand-over base (relabel_a1 + repath_a1, md5                                 ) below this header, with the
   SPEED edits of the note at its end. RETARGET: the pcs are `waddr! (AddrA.f_<function> + 0x..)` forms; no other image value in the text.
   Statements: the 11-15 statements with module paths renamed only.
   SPEED EDITION (    ; SUPERSEDES my plain edition         , whose SLOW row it answers): side_closer's
   alternatives in the order of the goals each closed in a profile build (9,11,7,3,4,10 first; under `solve` each
   alternative closes a goal or fails, so the same goals close). Statements unchanged. *)
(*                     (                    ): r2 port of         D17b/D6A/TfA_11.v by           's relabel_a1 + repath_a1 (base md5         ); no hand edit; otherwise statements and proofs as 11-15. *)
(*         (ASan trees.c,          ): _tr_flush_block on the dsl ASan image, part 8: the inline scan_tree over
   dyn_dtree (the twin of the dyn_ltree one) (+0x6c4 .. +0x840): its register states (SK / SH / SD / SG,           's on ASan's registers: a count-down
   x17 instead of an end pointer, the Len pointer in x5 and its shadow-check copy in x13) and the head / tail blocks:
   s2h_emitA / s2h_contA (+0x6c4), s2tnzA (+0x718) and s2tzA (+0x77c), each through the join (+0x47c) to the next head
   or the exit (+0x840). Every Len load is behind its shadow check (the state's zero shadow). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 MemFill RomRead TreesRod BitsLib BuildTreeLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab BuildTreeModel GenBitlenModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA StackA ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym RtCellsA TreesApi6a TrApi6a TreesRod6a TreesRodA6a DeflKitA6a TreesApiF6a FrameA TfA_1 TfA_3 TfA_4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import BtTac6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require TFB6u_1 TFB6u_3 CompressBlk6u_1 SendTree6u_1.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

(* a shadow byte by sh_rd, a tree entry through the function environment, else BtTac6a's (cells / cell) *)
Ltac tf_read_hook :=
  first [ sh_rd
        | lazymatch goal with
          | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
              lazymatch v with
              | pb ?tt ?i =>
                  match goal with H : cells sg m ?P 4 2%nat ?len (arr_get tt) |- _ =>
                    eapply (CompressBlk6u_1.pb_read4m sg m P len tt i a H); [lia | lia] end
              | arr_get bl_order_a ?i =>
                  match goal with H : cells sg m ?P 1 1%nat _ (arr_get bl_order_a) |- _ =>
                    eapply (bytes_read_at sg m P _ (arr_get bl_order_a) i a _ H);
                      [lia | pose proof (bl_order_bound i); lia | lia | reflexivity] end
              end
          end
        | bt_read_hook ].
Local Ltac symex_read_hook ::= tf_read_hook.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (buf : option Z) (bufp len last : Z).
Variables (RNG : footprint) (L : ABase.alayout) (LB : list ABase.ablock).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation SP := (sp - 112).
Local Abbreviation TM := (p_strm p + 88).

Hypothesis HH : TFHa F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB.
Local Abbreviation FI := (TfA_1.FI F mem0 mem S p PBL sp L LB).
Local Abbreviation KR := (TfA_3.KR S sp bufp len last).

Let HLb : BRH F S p PBL := tfa_L HH.
Let Hcf : call_frame F mem S PB PBL sp TFB_FRAME6a := tfa_fr HH.

Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw ?A, _) =>
      lazymatch A with
      | context [_ / 2 ^ 3] =>
          match goal with H : rng RNG _ _ |- _ =>
            eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | Z.div_mod_to_equations; lia] end
      | _ => match goal with H : rng RNG _ _ |- _ => acc_by H end
      end
  end.

Local Ltac side_closer :=
  try solve [ intros; cbn [TFB6u_1.tfF]; first [apply pb_range | apply bl_order_bound]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ => rewrite H; first [ f_equal; lia | reflexivity ] end
            | change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia
            | change (2 ^ 3) with 8 in *; zcond_close
            | cbn [TFB6u_1.tfF]; symex_read_auto
            | cbn [TFB6u_1.tfF]; bt_vfix; first [assumption | lia]
            | assumption
            | rewrite ?szwrap_small by lia; lia
            | sh_rd
            | sh_sep
            | symmetry; apply zw_u
            | symexF_acc ].

(* EVar 32 S, 33 last, 34 stored_len, 35 buf, 36 SP, 37 strm, 38 data_type mod 2 ^ 32 *)
Definition dVB : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2); (34%nat, 2 ^ 32); (35%nat, 2 ^ 64); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
   (38%nat, 2 ^ 32); (39%nat, 2 ^ 64)].
Definition KPA : list (Z * expr) :=
  [(9, EVar 32); (18, EVar 33); (20, EVar 34); (21, EVar 35); (23, ELit 2147450880);
   (8, EAdd (EVar 32) (ELit 5912)); (24, EAdd (EVar 32) (ELit 2047)); (19, EAdd (EVar 32) (ELit 2506));
   (2, EVar 36)].

Local Ltac run C fuel dirs rds pins pv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in dVB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals (TFB6u_1.tfF X) F0' RNG
           (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

(* open an FI memory: the state's cells and bounds, its zero shadow, the footprint's ranges *)
Local Ltac open_fi HF :=
  let HB := fresh "HB" in let HRC := fresh "HRC" in let MF := fresh "MF" in
  pose proof HF as HF'; destruct HF' as (HB & HRC & _ & MF & _); unfold mapped, TFB_FRAME6a, BT_FRAME6a in MF;
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in let Har := fresh "Har" in
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
  let TLc := fresh "TLc" in let TLd := fresh "TLd" in let TDd := fresh "TDd" in let BLc := fresh "BLc" in
  let BLd := fresh "BLd" in
  pose proof (arrays_fc s6a_segs _ _ _ TL Har) as TLc; pose proof (arrays_dl s6a_segs _ _ _ TL Har) as TLd;
  pose proof (arrays_dl s6a_segs _ _ _ TD Har) as TDd;
  pose proof (arrays_fc s6a_segs _ _ _ TB Har) as BLc; pose proof (arrays_dl s6a_segs _ _ _ TB Har) as BLd;
  cbn [toff tsize tree_fc tree_dl] in TLc, TLd, TDd, BLc, BLd;
  replace (S + 212 + 2) with (S + 214) in TLd by lia; replace (S + 2504 + 2) with (S + 2506) in TDd by lia;
  replace (S + 2748 + 2) with (S + 2750) in BLd by lia;
  let HSZ := fresh "HSZ" in
  pose proof (TfA_1.fi_shzS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH _ _ _ HF) as HSZ; unfold dsl_SIZE in HSZ;
  let HS8 := fresh "HS8" in pose proof (ubt_S8 _ _ (tfa_ub HH)) as HS8;
  let HAS := fresh "HAS" in let HASu := fresh "HASu" in
  pose proof (tfa_amS HH) as HAS; unfold dsl_SIZE in HAS; pose proof HAS as HASu; unfold amem_rng, SHB, HIGHMEM_LO in HASu;
  let HAS' := fresh "HAS'" in pose proof HAS as HAS';
  let HAF := fresh "HAF" in pose proof (tfa_amF HH) as HAF; unfold TFB_FRAME6a, BT_FRAME6a in HAF;
  let SH := fresh "SH" in pose proof (tf_sp_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH) as SH;
  unfold TFB_FRAME6a, BT_FRAME6a, HIGHMEM_LO in SH;
  let HRS := fresh "HRS" in pose proof (tfa_rS HH) as HRS; unfold dsl_SIZE in HRS;
  let HRSd := fresh "HRSd" in
  assert (HRSd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1))
    by (apply BtA_1.bt_shz_rng_div; [lia | lia | exact (tfa_rSs HH)]);
  let HRI := fresh "HRI" in pose proof (tfa_rI HH) as HRI.


(* the loop's constants: KR, &bl_tree, &bl_tree[REP_3_6 / REPZ_11_138 / REPZ_3_10].Freq, 4, 9 *)
Definition SK (R : bvmap 5 word) : Prop :=
  TfA_3.KR S sp bufp len last R /\ getr R 16 = zw (S + 2748) /\ getr R 10 = zw (S + 2812) /\ getr R 11 = zw (S + 2820)
  /\ getr R 12 = zw (S + 2816) /\ getr R 6 = zw 4 /\ getr R 7 = zw 9.
Definition SKP : list (Z * expr) :=
  TfA_4.KPA ++ [(16, EAdd (EVar 32) (ELit 2748)); (10, EAdd (EVar 32) (ELit 2812)); (11, EAdd (EVar 32) (ELit 2820));
                (12, EAdd (EVar 32) (ELit 2816)); (6, ELit 4); (7, ELit 9)].

(* the head, +0x6c4: Len pointers (x13 for the shadow check, x5), the count-down x17, curlen, count, max / min count,
   prevlen *)
Definition SH (mc : Z) (R : bvmap 5 word) (n pl c k mx mn : Z) : Prop :=
  SK R /\ getr R 13 = zw (S + 2510 + 4 * n) /\ getr R 5 = zw (S + 2510 + 4 * n) /\ getr R 17 = zw (mc + 1 - n)
  /\ getr R 15 = zw c /\ getr R 31 = zw k /\ getr R 14 = zw mx /\ getr R 29 = zw mn /\ getr R 22 = zw (pl mod 2 ^ 64).
Definition PTRP : list (Z * expr) :=
  [(13, EAdd (EAdd (EVar 32) (ELit 2510)) (EShl (EVar 38) 2)); (5, EAdd (EAdd (EVar 32) (ELit 2510)) (EShl (EVar 38) 2));
   (17, ESub (EAdd (EVar 37) (ELit 1)) (EVar 38))].
Definition SHP : list (Z * expr) :=
  SKP ++ PTRP ++ [(15, EVar 39); (31, EVar 41); (14, EVar 43); (29, EVar 44); (22, EVar 42)].

(* after the head's decision to emit, +0x6e8: curlen in x28, nextlen in x15, count + 1 in x30 *)
Definition SD (mc : Z) (R : bvmap 5 word) (n pl c nl k mx mn : Z) : Prop :=
  SK R /\ getr R 13 = zw (S + 2510 + 4 * n) /\ getr R 5 = zw (S + 2510 + 4 * n) /\ getr R 17 = zw (mc + 1 - n)
  /\ getr R 28 = zw c /\ getr R 15 = zw nl /\ getr R 30 = zw (k + 1) /\ getr R 31 = zw k /\ getr R 14 = zw mx
  /\ getr R 29 = zw mn /\ getr R 22 = zw (pl mod 2 ^ 64).
Definition SDP : list (Z * expr) :=
  SKP ++ PTRP ++ [(28, EVar 39); (15, EVar 40); (30, EAdd (EVar 41) (ELit 1)); (31, EVar 41); (14, EVar 43);
                  (29, EVar 44); (22, EVar 42)].

(* after the Freq updates, +0x718 (nextlen <> 0) or +0x77c (nextlen = 0): the count reset *)
Definition SG (mc : Z) (R : bvmap 5 word) (n c nl : Z) : Prop :=
  SK R /\ getr R 13 = zw (S + 2510 + 4 * n) /\ getr R 5 = zw (S + 2510 + 4 * n) /\ getr R 17 = zw (mc + 1 - n)
  /\ getr R 28 = zw c /\ getr R 15 = zw nl /\ getr R 30 = zw 0.
Definition SGP : list (Z * expr) :=
  SKP ++ PTRP ++ [(28, EVar 39); (15, EVar 40); (30, ELit 0)].

Definition SNEXT (mc n : Z) : word :=
  if n + 1 =? mc + 1 then ((waddr! (AddrA.f__tr_flush_block + 0x840)) : word)
  else ((waddr! (AddrA.f__tr_flush_block + 0x6c4)) : word).
Definition STGT (nl : Z) : word :=
  if nl =? 0 then ((waddr! (AddrA.f__tr_flush_block + 0x77c)) : word)
  else ((waddr! (AddrA.f__tr_flush_block + 0x718)) : word).

Definition SCL : list reg := [5; 13; 14; 15; 17; 22; 28; 29; 30; 31]%bv.

(* EVar 32 S, 33 last, 34 stored_len, 35 buf, 36 SP, 37 max_code, 38 n, 39 curlen, 40 nextlen, 41 count, 42 prevlen
   mod 2 ^ 64, 43 max_count, 44 min_count *)
Definition sVB : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2); (34%nat, 2 ^ 32); (35%nat, 2 ^ 64); (36%nat, 2 ^ 63); (37%nat, 600);
   (38%nat, 600); (39%nat, 16); (40%nat, 65536); (41%nat, 200); (42%nat, 2 ^ 64); (43%nat, 200); (44%nat, 10)].

Definition sC : cfg := CFG TFB6u_1.FBv [] [EVar 1%nat]
  [(addr! (AddrA.f__tr_flush_block + 0x6c4)); (addr! (AddrA.f__tr_flush_block + 0x6e8));
   (addr! (AddrA.f__tr_flush_block + 0x718)); (addr! (AddrA.f__tr_flush_block + 0x77c));
   (addr! (AddrA.f__tr_flush_block + 0x840))] [].

Local Ltac runs fuel dirs rds pins pv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in sVB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs sC fuel dirs rdv pinsv vbv NoRegions pv NoVals (TFB6u_1.tfF X) F0' RNG
           (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac skd H := destruct H as (HKR & Kbl & K16 & K18 & K17 & Kfour & Knine).
Local Ltac kd H := destruct H as (K8 & K9 & K20 & K21 & K23 & K18x & K24 & K19 & K2).
Local Ltac skregs HR Hfr := unfold SK; split; [unfold TfA_3.KR; bt_regs_of HR Hfr | bt_regs_of HR Hfr].
Local Ltac plm := rewrite ?Z.mod_mod by lia; reflexivity.
Local Ltac cntfin :=
  lazymatch goal with |- zw _ = zw _ =>
    f_equal; rewrite ?SendTree6u_1.lxor_ltb1 by lia; rewrite ?Z.eqb_refl;
    try (replace (_ =? _) with false by (symmetry; apply Z.eqb_neq; lia));
    vm_compute; reflexivity end.
Local Ltac sfin HR := first [ cbn [TFB6u_1.tfF]; bt_vfix; first [reflexivity | f_equal; lia] | plm | cntfin ].
Local Ltac post_s HR Hfr tst :=
  lazymatch goal with
  | H : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
      exists R; split; [exact H|]; split; [tst | bt_fr_weak Hfr]; try sfin HR
  end.

Lemma s2h_emitA : forall regs m1 m X mc n pl c k mx mn,
  FI m1 m X -> SH mc regs n pl c k mx mn -> 0 <= mc /\ mc + 1 < 61 -> 0 <= n <= mc -> 0 <= c <= 15 ->
  0 <= k < mx -> mx <= 138 -> 0 <= mn < 10 -> 0 <= bufp < 2 ^ 64 ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_dl X) i < 65536) ->
  (mx <= k + 1 \/ c <> Len X TD (n + 1)) ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0x6c4)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f__tr_flush_block + 0x6e8)) : word) m s6a_rom)
    /\ SD mc R n pl c (Len X TD (n + 1)) k mx mn
    /\ (forall r : reg, reg_in r SCL = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X mc n pl c k mx mn HF HSH Hmc Hn Hc Hk Hmx Hmn Hbufp Hdl Hcase.
  open_fi HF. destruct HSH as (HSK & Pp13 & Pp5 & P17 & P15 & P31 & P14 & P29 & P22). skd HSK. kd HKR.
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (Hdl (n + 1) ltac:(lia)) as Vnl.
  assert (Enl : pb (ds_dyn_dtree_dl X) (n + 1) = Len X TD (n + 1)) by (unfold Len; apply CompressBlk6u_1.pb_small; exact Vnl).
  unfold Len in *. cbn [tree_dl] in *.
  destruct (Z_le_gt_dec mx (k + 1)) as [C1|C1].
  - runs 30%nat [false; true] [RVal (ELit 0); RVal (EApp1 2 (EAdd (EVar 38) (ELit 1)))] SHP
        [S; last; len; bufp; SP; mc; n; c; 0; k; pl mod 2 ^ 64; mx; mn] X.
    post_s HR Hfr ltac:(unfold SD; split; [skregs HR Hfr|]; bt_regs_of HR Hfr).
  - runs 30%nat [false; false; false] [RVal (ELit 0); RVal (EApp1 2 (EAdd (EVar 38) (ELit 1)))] SHP
        [S; last; len; bufp; SP; mc; n; c; 0; k; pl mod 2 ^ 64; mx; mn] X.
    post_s HR Hfr ltac:(unfold SD; split; [skregs HR Hfr|]; bt_regs_of HR Hfr).
  all: try (cbn [TFB6u_1.tfF]; bt_vfix; first [reflexivity | f_equal; lia]).
Qed.

Lemma s2h_contA : forall regs m1 m X mc n pl c k mx mn,
  FI m1 m X -> SH mc regs n pl c k mx mn -> 0 <= mc /\ mc + 1 < 61 -> 0 <= n <= mc -> 0 <= c <= 15 ->
  0 <= k < mx -> mx <= 138 -> 0 <= mn < 10 -> 0 <= bufp < 2 ^ 64 ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_dl X) i < 65536) ->
  k + 1 < mx -> c = Len X TD (n + 1) ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0x6c4)) : word) m s6a_rom)
           (mkst R (SNEXT mc n) m s6a_rom)
    /\ SH mc R (n + 1) pl c (k + 1) mx mn
    /\ (forall r : reg, reg_in r SCL = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X mc n pl c k mx mn HF HSH Hmc Hn Hc Hk Hmx Hmn Hbufp Hdl C1 Ec.
  open_fi HF. destruct HSH as (HSK & Pp13 & Pp5 & P17 & P15 & P31 & P14 & P29 & P22). skd HSK. kd HKR.
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (Hdl (n + 1) ltac:(lia)) as Vnl.
  assert (Enl : pb (ds_dyn_dtree_dl X) (n + 1) = Len X TD (n + 1)) by (unfold Len; apply CompressBlk6u_1.pb_small; exact Vnl).
  unfold Len in *. cbn [tree_dl] in *. unfold SNEXT.
  destruct (Z.eqb_spec (n + 1) (mc + 1)) as [En|En].
  - runs 30%nat [false; false; true; true] [RVal (ELit 0); RVal (EApp1 2 (EAdd (EVar 38) (ELit 1)))] SHP
        [S; last; len; bufp; SP; mc; n; c; 0; k; pl mod 2 ^ 64; mx; mn] X.
    post_s HR Hfr ltac:(unfold SH; split; [skregs HR Hfr|]; bt_regs_of HR Hfr).
  - runs 30%nat [false; false; true; false] [RVal (ELit 0); RVal (EApp1 2 (EAdd (EVar 38) (ELit 1)))] SHP
        [S; last; len; bufp; SP; mc; n; c; 0; k; pl mod 2 ^ 64; mx; mn] X.
    post_s HR Hfr ltac:(unfold SH; split; [skregs HR Hfr|]; bt_regs_of HR Hfr).
  all: try (cbn [TFB6u_1.tfF]; bt_vfix; first [reflexivity | f_equal; lia]).
Qed.

Lemma s2tnzA : forall regs m1 m X mc n c nl,
  FI m1 m X -> SG mc regs n c nl -> 0 <= mc /\ mc + 1 < 61 -> 0 <= n <= mc -> 0 <= c <= 15 -> 0 < nl < 65536 ->
  0 <= bufp < 2 ^ 64 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0x718)) : word) m s6a_rom)
           (mkst R (SNEXT mc n) m s6a_rom)
    /\ SH mc R (n + 1) c nl 0 (fst (SendTree6u_1.cntsnz c nl)) (snd (SendTree6u_1.cntsnz c nl))
    /\ (forall r : reg, reg_in r SCL = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X mc n c nl HF HG Hmc Hn Hc Hnl Hbufp. open_fi HF.
  destruct HG as (HSK & Pp13 & Pp5 & P17 & P28 & P15 & P30). skd HSK. kd HKR.
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  unfold SendTree6u_1.cntsnz, SNEXT.
  destruct (Z.eqb_spec c nl) as [Ecn|Ecn]; destruct (Z.eqb_spec (n + 1) (mc + 1)) as [En|En]; cbn [fst snd].
  - subst c. runs 30%nat [true] NoReads SGP [S; last; len; bufp; SP; mc; n; nl; nl] X.
    post_s HR Hfr ltac:(unfold SH; split; [skregs HR Hfr|]; bt_regs_of HR Hfr).
  - subst c. runs 30%nat [false] NoReads SGP [S; last; len; bufp; SP; mc; n; nl; nl] X.
    post_s HR Hfr ltac:(unfold SH; split; [skregs HR Hfr|]; bt_regs_of HR Hfr).
  - runs 30%nat [true] NoReads SGP [S; last; len; bufp; SP; mc; n; c; nl] X.
    post_s HR Hfr ltac:(unfold SH; split; [skregs HR Hfr|]; bt_regs_of HR Hfr).
  - runs 30%nat [false] NoReads SGP [S; last; len; bufp; SP; mc; n; c; nl] X.
    post_s HR Hfr ltac:(unfold SH; split; [skregs HR Hfr|]; bt_regs_of HR Hfr).
  all: try plm.
  all: try (lazymatch goal with |- getr ?R ?r = _ =>
              let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
              rewrite ?SendTree6u_1.lxor_ltb1 by lia; rewrite ?Z.eqb_refl;
              try (replace (_ =? _) with false by (symmetry; apply Z.eqb_neq; lia));
              vm_compute; reflexivity end).
Qed.

Lemma s2tzA : forall regs m1 m X mc n c,
  FI m1 m X -> SG mc regs n c 0 -> 0 <= mc /\ mc + 1 < 61 -> 0 <= n <= mc -> 0 <= c <= 15 -> 0 <= bufp < 2 ^ 64 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0x77c)) : word) m s6a_rom)
           (mkst R (SNEXT mc n) m s6a_rom)
    /\ SH mc R (n + 1) c 0 0 138 3
    /\ (forall r : reg, reg_in r SCL = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X mc n c HF HG Hmc Hn Hc Hbufp. open_fi HF.
  destruct HG as (HSK & Pp13 & Pp5 & P17 & P28 & P15 & P30). skd HSK. kd HKR.
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen. unfold SNEXT.
  destruct (Z.eqb_spec (n + 1) (mc + 1)) as [En|En].
  - runs 30%nat [true] NoReads SGP [S; last; len; bufp; SP; mc; n; c; 0] X.
    post_s HR Hfr ltac:(unfold SH; split; [skregs HR Hfr|]; bt_regs_of HR Hfr).
  - runs 30%nat [false] NoReads SGP [S; last; len; bufp; SP; mc; n; c; 0] X.
    post_s HR Hfr ltac:(unfold SH; split; [skregs HR Hfr|]; bt_regs_of HR Hfr).
  all: try plm.
Qed.

End Walk.
End FXG.
