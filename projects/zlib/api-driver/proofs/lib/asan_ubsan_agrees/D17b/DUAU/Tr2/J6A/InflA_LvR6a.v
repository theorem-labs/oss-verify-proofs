(*                      (                  ; the     's        rule (b)): 2 Section lemma(s) pinned with `Proof using`, the exact lists Rocq's Suggest Proof Using reported for the current proofs (      round zsug1). *)
(*                       Both-route DECIMAL check (                   rule):                                      (image upper bounds included) over this text: 0 hits, so no 11-15 image / shadow / .got value remains. *)
(*                      (                          helper;                      ;            row): AU twin by the 11-15 Both
   route (port_r4 +            , retarget_r5 +            ;                          ,                   ), then                 
   (REVIEW decisions / fixed-table aliases / AddrAUo struct names / comment addresses): {}. Dis compare AU r2 vs 17b Both:
   EQUAL up to addresses (                   ,          ; data objects EQUAL). *)
(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                               2 border Require(s) re-pointed at the twin's D17b/ texts, 20 line(s) changed; nothing else differs *)
(* A2 (             )            (RELEASE work,             's cut                                 ): the BOTH image's
   twin of                   (template         ), a MIDDLE text (no machine step of its own: it composes
   Both/J6A/InflA_LvR1a.lv_T1A, InflA_LvR5a's lv_T2A_adl / lv_T2A_crc and InflA_LvR3a.lv_T4A).
   WHAT CHANGES AGAINST THE TEMPLATE (the OLD / NEW rows are in my note for this text):
   - the Requires of bound texts take `.Both.`;
   - lv_preA: the stale next n0 is gone from the premise and the post's records (as lv_T1A, ruled       );
   - its post's registers at lv4_D are the both ones: `getr R4 10 = zw (S + 72)` (the template: x16), `getr R4 12 =
     zw (is_mode s)`, `getr R4 20 = zw (ir_out r - ir_left r)`, `getr R4 19 = zw flush` (InflA_LvR3a.lv_T4A's load),
     `getr R4 17 = zw (ir_have r)` (a7 holds have: kept by the skips, restored by InflA_Lv3a after the check's
     call), `getr R4 1 = zw FK` (the template: `getr R4 10 = zw FK`); the template's `getr R4 29 = zw (ir_left r)` is
     gone (left is LMEMA's frame cell la_leftc);
   - lv_pre_frame is the template's list, word for word (every register the both walks change is in it).
   cLA, sh_img_below, ck_tabs_agree are the template's, word for word.
   WHERE THE RULED PREMISES OF MY RE-WALKS ARE DISCHARGED: `have`: HERE for the check (InflA_LvR5a's lv_T2A_adl /
   lv_T2A_crc take x17 = have: the both LVARSA's first conjunct at pca_leave, through lv_T1A's frame, which has no
   17; the bound is this lemma's own premise `0 <= ir_have r < 2 ^ 31`, the template's) and handed on in the post
   (`getr R4 17 = zw (ir_have r)`) for InflA_LvR7a. `HpN` is discharged in InflA_LvR5a. *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_LvR6a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G6 (g-residue,           ): inf_leave up to the updatewindow decision over the relation, the first
   part of                   's twin: lv_preA composes lv_T1A (RESTORE, totals), lv_T2A_adl / lv_T2A_crc (the check)
   and lv_T4A (data_type), from pca_leave to lv4_D, with LMEMA for the model's state after the leave's stores
   (J6U's sL over sR / cR) and cLA (J6U's cL with cTA). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Infl6B. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Infl6C.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Lv1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Lv2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Lv4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR5a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(* ckA over sT's state is ckA over the state before it only through UPDATE_CHECK_bytes' flags test *)
#[local] Transparent UPDATE_CHECK_bytes.

(* the shadow of an image range lies below HighMem and below HighMem's shadow *)
Lemma sh_img_below : forall P len, 0 <= P -> 0 < len -> P + len <= AddrAU.img_hi ->
  shadow_of P + Z.of_nat (nshz P len) <= HIGHMEM_LO /\ shadow_of P + Z.of_nat (nshz P len) <= shadow_of HIGHMEM_LO.
Proof.
  intros P len H0 H1 H2. unfold shadow_of, nshz, SHB, HIGHMEM_LO.
  rewrite !Z.shiftr_div_pow2 by lia. rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
  Z.div_mod_to_equations. lia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* the crc tables' shadow is kept by a change to client memory and to the callees' stack's shadow *)
Lemma ck_tabs_agree : forall (M M' : word -> option byte) (F : franges) (ZP S CSP : Z),
  amem_rng ZP 112 -> amem_rng S 7176 -> HIGHMEM_LO <= CSP - IA_CSTK ->
  (forall x, in_franges F x -> in_franges (stk_out CSP IA_CSTK ++ [(ZP, 112); (S, 7176)]) x) ->
  agree_out F M M' -> ck_tabs_shz0 M -> ck_tabs_shz0 M'.
Proof using.
  intros M M' F ZP S CSP AmZ AmS CHi HF HA (T1 & T2 & T3).
  assert (D : forall P len, 0 <= P -> 0 < len -> P + len <= AddrAU.img_hi ->
              disj_franges F (shadow_of P) (Z.of_nat (nshz P len))).
  { intros P len H0 H1 H2 y Hy Hin. apply HF in Hin.
    pose proof (sh_img_below P len H0 H1 H2) as (B1 & B2).
    assert (AmP : amem_rng P len) by (unfold amem_rng, SHB; lia).
    assert (Mono : shadow_of HIGHMEM_LO <= shadow_of (CSP - IA_CSTK)).
    { unfold shadow_of, HIGHMEM_LO in *. rewrite !Z.shiftr_div_pow2 by lia. apply Z.add_le_mono_r.
      apply Z.div_le_mono; lia. }
    unfold stk_out in Hin. cbn [app in_franges] in Hin.
    destruct Hin as [Hin|[Hin|[Hin|[Hin|[]]]]].
    - lia.
    - lia.
    - exact (no_shadow_inS ZP 112 P len y AmZ AmP H1 Hin Hy).
    - exact (no_shadow_inS S 7176 P len y AmS AmP H1 Hin Hy). }
  split; [|split].
  - exact (shz0_agree s6a_segs F M M' _ _ HA (D AddrAU.d_crc_table 1024 ltac:(lia) ltac:(lia) ltac:(lia)) T1).
  - exact (shz0_agree s6a_segs F M M' _ _ HA (D AddrAU.d_crc_braid_table 4096 ltac:(lia) ltac:(lia) ltac:(lia)) T2).
  - exact (shz0_agree s6a_segs F M M' _ _ HA (D AddrAU.d_x2n_table 128 ltac:(lia) ltac:(lia) ltac:(lia)) T3).
Qed.

Section LvR6.
  Variable v : icvA.
  Local Abbreviation ZP := (ca_ZP v). Local Abbreviation S := (ca_S v). Local Abbreviation NI := (ca_NI v).
  Local Abbreviation NO := (ca_NO v). Local Abbreviation CSP := (ca_CSP v). Local Abbreviation FK := (ca_FK v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)). Local Abbreviation flush := (ca_flush v).
  Hypothesis ADLER : adler32_run6aF_any.
  Hypothesis CRC : crc32_run6aF.

  (** J6U's cL with cTA *)
  Definition cLA (s : inflate_state) (c : icall) (r : iregs) : icall :=
    icset_data_type (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.noupd s r then cTA v c r else icset_adler (cTA v c r) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.ckA s c r))
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.dtv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.sL s c r)).

  (* the both image (A2           ): lv_T1A's [10; 11; 12; 13; 14; 15; 20], lv2_frameA and lv_T4A's
     [10; 11; 12; 13; 14; 19]: every one is in the template's list, which stands *)
  Definition lv_pre_frame : list reg := [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 19; 20; 22; 28; 29; 30; 31]%bv.

  Local Ltac frw Fr := first [exact Fr | intros q Hq; apply Fr; eapply reg_in_sub; [| exact Hq]; reflexivity].

  (* the both image (A2           ): no stale next n0 (the both loop_postA at SLeave gives LMEMA with the true next,
     only ret's slot stale), as lv_T1A *)
  Lemma lv_preA : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs) (rt : Z) (R : bvmap 5 word)
                         (M : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_ret r rt)) M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LREGA_leave v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 M ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r <= NO -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r <= NI -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r < 64 ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_total_in c < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_total_out c < 2 ^ 64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_total s < 2 ^ 64 ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wrap s < 8 -> - 2 ^ 31 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_flags s < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_check s < 2 ^ 64 ->
    - 2 ^ 31 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_last s < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s < 2 ^ 31 ->
    (forall i, 0 <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_outbuf c) i < 256) ->
    exists R4 M4,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_leave) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Lv4a.lv4_D) M4 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.sL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.sR s r) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR c r) r) (cLA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.sR s r) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR c r) r)
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_ret r rt)) M4
      (* the both image: a0 = &wsize, a2 = mode, s3 = flush (lv_T4A); s4 = out - left from lv_T1A on; a7 = have
         (kept by the skips, restored after the check's call); ra = FK; no register holds out or left *)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R4 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 72) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R4 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R4 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R4 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R4 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R4 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FK
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q lv_pre_frame = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R4 q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_out CSP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK ++ [(ZP, 112); (S, 7176)]) M M4 /\ (forall x, M x <> None -> M4 x <> None).
  Proof using ADLER CRC.
    intros RNG s c r rt R M C FP HM HR TABS Hput Hnx Hhv Hlo Hn Hout Hhd Hbt Htin Htout Htot Hw Hfl Hck Hla Hmd Hob.
    (* the both LREGA_leave: LFIXLA (x2, x8, x9, x18, x21 = SHB, x27, x24, x3, x4, x1 = FK), LVARSA (x17 = have,
       x23 = hold, x5 = bits), x26 = ret *)
    pose proof HR as (LF & LV & H26).
    destruct LF as (G2 & G8 & G9 & G18 & G21 & G27 & G24 & G3 & G4 & G1).
    destruct LV as (G17 & G23 & G5). cbn [w_r] in G17, G23, G5.
    destruct (lv_T1A v RNG s c r rt R M C FP HM HR Hput Hnx Hhv Hlo Hout Hhd Hbt Htin Htout Htot)
      as (R1 & M1 & MS1 & HM1 & B14 & B20 & B11 & B13 & Fr1 & AG1 & GR1).
    set (s1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.sR s r) in *. set (c1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.cR c r) in *.
    set (s2 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.sT s1 r) in *. set (c2 := cTA v c1 r) in *.
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (ia_CShi v C) as CHi.
    pose proof (ia_sep_facts v C)
      as (DZF & DSF & DZS & DNF & DNZ & DNS & Fa1 & Fa2 & Fa3 & Csp & CZ1 & CZ2 & CZ3 & CS1 & CS2 & CS3 & AmFr).
    assert (Sub : forall x, in_franges [(ZP, 112); (S, 7176)] x ->
                            in_franges (stk_out CSP IA_CSTK ++ [(ZP, 112); (S, 7176)]) x).
    { intros x Hx. unfold stk_out. cbn [app in_franges] in Hx |- *. right; right; exact Hx. }
    assert (TABS1 : ck_tabs_shz0 M1) by exact (ck_tabs_agree M M1 _ ZP S CSP Am_Z Am_S CHi Sub AG1 TABS).
    (* the check: lv_T2A_adl unless the check is computed by crc32 *)
    assert (H2 : exists R2 M2,
        mstepsF s6a_segs RNG (mkst R1 (zw lv1_A) M1 s6a_rom) (mkst R2 (zw lv2_K) M2 s6a_rom)
        /\ LMEMA v (mkW (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.noupd s2 r then s2 else iset_check s2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.ckA s2 c2 r))
                         (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.noupd s2 r then c2 else icset_adler c2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.ckA s2 c2 r)) (irset_ret r rt)) M2
        /\ getr R2 1 = zw FK /\ getr R2 17 = zw (ir_have r)
        /\ (forall q, reg_in q lv2_frameA = false -> getr R2 q = getr R1 q)
        /\ agree_out (stk_out CSP IA_CSTK ++ [(ZP, 112); (S, 7176)]) M1 M2 /\ (forall x, M1 x <> None -> M2 x <> None)).
    { (* cTA and cR leave the output buffer alone *)
      assert (Hob2 : forall i, 0 <= i < ir_put r -> 0 <= arr_get (ic_outbuf c2) i < 256) by exact Hob.
      (* the both image: lv_T1A's frame [10; 11; 12; 13; 14; 15; 20] keeps x1 = FK, x2, x9, x17 = have, x21 *)
      assert (G1' : getr R1 1 = zw FK) by (rewrite (Fr1 1%bv eq_refl); exact G1).
      assert (G9' : getr R1 9 = zw FA) by (rewrite (Fr1 9%bv eq_refl); exact G9).
      assert (G21' : getr R1 21 = zw SHB) by (rewrite (Fr1 21%bv eq_refl); exact G21).
      assert (G17' : getr R1 17 = zw (ir_have r)) by (rewrite (Fr1 17%bv eq_refl); exact G17).
      assert (G2' : getr R1 2 = zw CSP) by (rewrite (Fr1 2%bv eq_refl); exact G2).
      (* split on noupd without rewriting the goal, so lv_T2A_adl's post fits it as it stands *)
      assert (NUc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.noupd s2 r = true \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.noupd s2 r = false)
        by (destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.noupd s2 r); [left | right]; reflexivity).
      destruct NUc as [NU2|NU2].
      - exact (lv_T2A_adl v ADLER RNG s2 c2 (irset_ret r rt) R1 M1 C FP HM1 Hput Hlo Hn Hout Hw
                 ltac:(intros E; change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.noupd s2 r = false) in E; rewrite NU2 in E; discriminate E)
                 Hck Hob2 Hhv G9' G21' B14 B13 G17' B20 B11 G2' G1').
      - destruct (Z.eq_dec (is_flags s) 0) as [F0|Fn].
        + exact (lv_T2A_adl v ADLER RNG s2 c2 (irset_ret r rt) R1 M1 C FP HM1 Hput Hlo Hn Hout Hw (fun _ => F0) Hck Hob2
                   Hhv G9' G21' B14 B13 G17' B20 B11 G2' G1').
        + assert (W4 : Z.land (is_wrap s2) 4 <> 0 /\ ir_out r <> ir_left r).
          { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.noupd in NU2. apply orb_false_iff in NU2. destruct NU2 as (N1 & N2).
            apply Z.eqb_neq in N1. apply Z.eqb_neq in N2. split; [exact N2 | lia]. }
          rewrite NU2.
          exact (lv_T2A_crc v CRC RNG s2 c2 (irset_ret r rt) R1 M1 C FP HM1 TABS1 Hput Hlo Hn Hout Hw Fn Hfl Hck
                   (proj1 W4) (proj2 W4) Hob2 Hhv G9' G21' B14 B13 G17' B20 B11 G2'). }
    destruct H2 as (R2 & M2 & MS2 & HM2 & D1 & D17 & Fr2 & AG2 & GR2).
    (* the post-check state is J6U's sL over (s1, c1), definitionally once the noupd case is fixed *)
    assert (Es : (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.noupd s2 r then s2 else iset_check s2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.ckA s2 c2 r)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.sL s1 c1 r)
      by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.sL; reflexivity).
    assert (Ec : icset_data_type (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.noupd s2 r then c2 else icset_adler c2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.ckA s2 c2 r))
                                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.dtv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.sL s1 c1 r)) = cLA s1 c1 r)
      by (unfold cLA; reflexivity).
    rewrite Es in HM2.
    assert (Ebm : is_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.sL s1 c1 r) = ir_bits r /\ is_last (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.sL s1 c1 r) = is_last s
                  /\ is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.sL s1 c1 r) = is_mode s).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.sL. destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6B.noupd s1 r); (split; [|split]); reflexivity. }
    destruct Ebm as (Eb & El & Em).
    (* InflA_LvR3a.lv_T4A (the both one): no register premise for &mode or its shadow address (frame cells) *)
    destruct (lv_T4A v RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Infl6C.sL s1 c1 r) _ (irset_ret r rt) R2 M2 C FP HM2 Hput ltac:(rewrite Eb; lia)
                ltac:(rewrite El; lia) ltac:(rewrite Em; lia)
                ltac:(rewrite (Fr2 9%bv eq_refl), (Fr1 9%bv eq_refl); exact G9)
                ltac:(rewrite (Fr2 18%bv eq_refl), (Fr1 18%bv eq_refl); exact G18)
                ltac:(rewrite (Fr2 21%bv eq_refl), (Fr1 21%bv eq_refl); exact G21))
      as (R4 & bs & MS4 & Ebs & HM4 & B10 & B12 & B19 & Fr4).
    rewrite Ec in HM4.
    exists R4, (wbytes M2 (zw (ZP + 88)) bs).
    split; [eapply mstepsF_trans; [exact MS1|]; eapply mstepsF_trans; [exact MS2 | exact MS4]|].
    split; [exact HM4|].
    split; [exact B10|]. split; [rewrite B12, Em; reflexivity|].
    split; [rewrite (Fr4 20%bv eq_refl), (Fr2 20%bv eq_refl); exact B20|].
    split; [exact B19|].
    split; [rewrite (Fr4 17%bv eq_refl); exact D17|].
    split; [rewrite (Fr4 1%bv eq_refl); exact D1|].
    split.
    { intros q Hq. rewrite (Fr4 q ltac:(eapply reg_in_sub; [| exact Hq]; reflexivity)).
      rewrite (Fr2 q ltac:(eapply reg_in_sub; [| exact Hq]; reflexivity)).
      apply Fr1. eapply reg_in_sub; [| exact Hq]; reflexivity. }
    split.
    { apply (agree_out_trans _ M M2).
      - apply (agree_out_trans _ M M1); [| exact AG2].
        exact (agree_out_weaken _ _ _ _ AG1 Sub).
      - subst bs.
        apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes'; lia |].
        rewrite length_Z_to_le_bytes'. intros y Hy. unfold stk_out. cbn [app in_franges].
        right; right; left. lia. }
    intros x Hx. apply wbytes_grows, GR2, GR1, Hx.
  Qed.
End LvR6.
End FXG.
