(*                      (                  ; the     's        rule (b)): 3 Section lemma(s) pinned with `Proof using`, the exact lists Rocq's Suggest Proof Using reported for the current proofs (      round zsug1). *)
(*                       Both-route DECIMAL check (                   rule):                                      (image upper bounds included) over this text: 0 hits, so no 11-15 image / shadow / .got value remains. *)
(*                      (                   ,     , proof text only, no statement line changed): {'AMF': 2}; AMF / SWEEP / DPC carry          's      edits of the placed ASan r2 twin (cleared-context lia first, the old
   tactic as the last alternative; the sweep as do 15 x3 + repeat); SAVED = ia_saved's sweep as do 5 x2 + repeat. *)
(*                      (                          helper;                      ;            row): AU twin by the 11-15 Both
   route (port_r4 +            , retarget_r5 +            ;                          ,                   ), then                 
   (REVIEW decisions / fixed-table aliases / AddrAUo struct names / comment addresses): {}. Dis compare AU r2 vs 17b Both:
   EQUAL up to addresses (                   ,          ; data objects EQUAL). *)
(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* A2 (             )            (RELEASE work,             's cut                                 ): the BOTH image's
   twin of                   (template         ), a MIDDLE text (no machine step of its own: it applies
   Both/J6A/InflA_Lv6a's four walks over the relation).
   WHAT CHANGES AGAINST THE TEMPLATE (the OLD / NEW rows are in my note for this text):
   - the Requires of bound texts take `.Both.`;
   - MOVED REGISTERS: the return code is in s10 (x26; the template: s7 = x23); have is in a7 (x17) at the skip point
     and in s5 (x21) at updatewindow's return (the template: s11 = x27 at both); FK goes back to ra (x1; the
     template: a0 = x10);
   - REGISTERS THAT BECAME FRAME CELLS: left is LMEMA's frame cell la_leftc (FA + 496): the premises `getr R 29 = zw
     (ir_left r)` (lv_T6A) and `getr R 19 = zw (ir_left r)` (lv_T6okA, lv_T6fA) are gone; in = NI - 4 is frame 344;
   - A FRAME CELL THAT BECAME A REGISTER: flush is in s3 (x19): lv_T6A and lv_T6okA take `getr R 19 = zw flush`
     (the template read frame 232); InflA_LvR3a.lv_T4A's post supplies it and every walk after it keeps x19;
   - at updatewindow's return x21 is have, NOT the shadow base: lv_T6okA and lv_T6fA have no `getr R 21 = zw SHB`
     premise (the both walks read mode's shadow address from frame 504 and restore a7 := s5);
   - lv_T6fA takes `0 <= ir_have r < 2 ^ 31` where the template took `0 <= ir_left r < 2 ^ 31` (the register the
     walk restores);
   - the frame lists: lv_T6A `[10; 11; 12; 26]`; lv_T6okA `[1; 10; 11; 12; 17; 26]`; lv_T6fA `[1; 10; 11; 17; 26]`;
   - the slot area is IA_SLOTS.
   retvA is the template's, word for word. The memories are the template's.
   WHERE THE RULED PREMISES OF MY RE-WALKS ARE DISCHARGED: `have` is handed on: the three lemmas take x17 / x21 =
   have as premises (InflA_LvR3a.lv_T5A's posts and the callee's kept registers supply them where the leave is
   composed). `HpN` is not met in this text. *)
(*                    driver (unpadded) world, second mechanical pass: 0 range pairs, 0 lower bounds, 0 guards *)
(*                    driver (unpadded) world, mechanical part:  *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_LvR4a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G6 (g-residue,           ): inf_leave's last leg over the relation, after updatewindow or its
   skip (the twins of J6U/Infl6B's lv_ret / lv_R0):
   - lv_T6A: from the skip point lv5_S to the return block lv6_E with s11 = the model's return code (retvA: Z_BUF_ERROR
     when nothing moved or the flush is Z_FINISH and ret is Z_OK, else ret); memory unchanged;
   - lv_T6okA: updatewindow returned 0 at lv5_RU: on to lv5_S, then as lv_T6A;
   - lv_T6fA: updatewindow returned nonzero: state->mode := MEM (LMEMA for iset_mode s MEM), s11 = Z_MEM_ERROR. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Lv5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Lv6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_En1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR1a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section LvR4.
  Variable v : icvA.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation FK := (ca_FK v). Local Abbreviation flush := (ca_flush v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  (** J6U's retv over icvA (the input counts the 4-byte pad) *)
  Definition retvA (r : iregs) : Z :=
    if (((wrap32 (NI - 4 - ir_have r) =? 0) && (ir_out r - ir_left r =? 0)) || (flush =? Z_FINISH))
       && (ir_ret r =? Z_OK) then Z_BUF_ERROR else ir_ret r.

  Local Ltac fs Fsl := apply Fsl; unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right]).

  (** the skip point to the return block *)
  (* the both image (A2           ): left, out and in are read from the frame cells 496 / 424 / 344 (LMEMA's la_leftc
     and la_outc, ia_fslots); a7 (x17) = have, s3 (x19) = flush, s10 (x26) = the return code *)
  Lemma lv_T6A : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs) (rtw : Z) (R : bvmap 5 word)
                        (M : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_ret r rtw)) M ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r <= NI -> - 2 ^ 31 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r < 2 ^ 31 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r) ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Lv5a.lv5_S) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Lv6a.lv6_E) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (retvA r) /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 26]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using.
    intros RNG s c r rtw R M C FP HM Hlo Hout Hhv Hret G9 G17 G19 G26.
    pose proof (ia_fp_facts v RNG C FP) as (Rfr & _).
    pose proof (ia_sep_facts v C) as (_ & _ & _ & _ & _ & _ & Fa1 & Fa2 & Fa3 & Csp & _).
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). pose proof (ia_flush v C) as Cfl.
    pose proof (la_fr _ _ _ HM) as (_ & Fsl).
    pose proof (la_outc _ _ _ HM) as C424. cbn [w_r ir_out irset_ret] in C424.
    pose proof (la_leftc _ _ _ HM) as C496. cbn [w_r ir_left irset_ret] in C496.
    assert (Rf : rng RNG FA IA_SLOTS) by (eapply rng_sub; [exact Rfr | lia | lia]).
    assert (G26' : getr R 26 = zw (ir_ret r mod 2 ^ 64)) by (rewrite zw_mod; exact G26).
    assert (Ebuf : bufc (NI - 4) (ir_have r) (ir_left r) (ir_out r) flush (ir_ret r mod 2 ^ 64)
                   = ((((wrap32 (NI - 4 - ir_have r) =? 0) && (ir_out r - ir_left r =? 0)) || (flush =? Z_FINISH))
                      && (ir_ret r =? Z_OK))).
    { (* r8: have may pass NI - 4 (inflate_fast hands primed bytes back into the pad), so in_ wraps *)
      assert (EW : (wrap32 (NI - 4 - ir_have r) =? 0) = (NI - 4 - ir_have r =? 0)).
      { rewrite wrap32_mod.
        destruct (Z.eqb_spec ((NI - 4 - ir_have r) mod 2 ^ 32) 0) as [E|E];
          destruct (Z.eqb_spec (NI - 4 - ir_have r) 0) as [E'|E']; try reflexivity; exfalso;
          [apply E'; Z.div_mod_to_equations; lia | apply E; rewrite E'; reflexivity]. }
      unfold bufc, Z_FINISH, Z_OK. rewrite EW.
      destruct (Z.eqb_spec (NI - 4) (ir_have r)); destruct (Z.eqb_spec (NI - 4 - ir_have r) 0); try lia;
      destruct (Z.eqb_spec (ir_out r) (ir_left r)); destruct (Z.eqb_spec (ir_out r - ir_left r) 0); try lia;
      destruct (Z.eqb_spec (ir_ret r mod 2 ^ 64) 0) as [E|E]; destruct (Z.eqb_spec (ir_ret r) 0) as [E'|E'];
      try reflexivity; exfalso;
      first [ apply E'; Z.div_mod_to_equations; lia | apply E; rewrite E'; reflexivity ]. }
    destruct (bufc (NI - 4) (ir_have r) (ir_left r) (ir_out r) flush (ir_ret r mod 2 ^ 64)) eqn:B.
    - (* InflA_Lv6a.ia_lv6_buf: the frame cells 344 (in), 424 (out), 496 (left) *)
      destruct (ia_lv6_buf M R FA (NI - 4) (ir_have r) (ir_left r) (ir_out r) flush (ir_ret r mod 2 ^ 64) RNG
                  G9 G17 G19 G26' ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Cfl
                  ltac:(apply Z.mod_pos_bound; lia) ltac:(fs Fsl) C424 C496 Rf B) as (R' & MS & B26 & Fr).
      exists R'. split; [exact MS|]. split; [|exact Fr].
      rewrite B26. unfold retvA. rewrite <- Ebuf. reflexivity.
    - destruct (ia_lv6_keep M R FA (NI - 4) (ir_have r) (ir_left r) (ir_out r) flush (ir_ret r mod 2 ^ 64) RNG
                  G9 G17 G19 G26' ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Cfl
                  ltac:(apply Z.mod_pos_bound; lia) ltac:(fs Fsl) C424 C496 Rf B) as (R' & MS & Fr).
      exists R'. split; [exact MS|]. split; [|intros q Hq; apply Fr; eapply reg_in_sub; [| exact Hq]; reflexivity].
      rewrite (Fr 26%bv eq_refl). unfold retvA. rewrite <- Ebuf. exact G26.
  Qed.

  (** updatewindow returned 0: the skip point, then the return block *)
  (* the both image (A2           ): at updatewindow's return s5 (x21) = have (InflA_Lv5a's call post; it is NOT the
     shadow base here); the walk restores a7 := have and ra := FK (frame 408) *)
  Lemma lv_T6okA : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs) (rtw : Z) (R : bvmap 5 word)
                          (M : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_ret r rtw)) M ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r <= NI -> - 2 ^ 31 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r < 2 ^ 31 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r) ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Lv5a.lv5_RU) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Lv6a.lv6_E) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (retvA r) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FK
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [1; 10; 11; 12; 17; 26]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using.
    intros RNG s c r rtw R M C FP HM Hlo Hout Hhv Hret G9 G10 G21 G19 G26.
    pose proof (ia_fp_facts v RNG C FP) as (Rfr & Rz & Rs & Rn & Rcs & Rimg & Rzsh & Rsh & Rns).
    pose proof (ia_sep_facts v C)
      as (DZF & DSF & DZS & DNF & DNZ & DNS & Fa1 & Fa2 & Fa3 & Csp & CZ1 & CZ2 & CZ3 & CS1 & CS2 & CS3 & AmFr).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (ia_FK v C) as CFK. pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (la_fr _ _ _ HM) as (_ & Fsl).
    pose proof (la_sh _ _ _ HM) as (ZS & _).
    assert (Rf : rng RNG FA IA_SLOTS) by (eapply rng_sub; [exact Rfr | lia | lia]).
    assert (AmF : amem_rng FA IA_SLOTS) by (first [ (clear - Am_F Fa1; unfold amem_rng in *; lia) | (clear - AmFr Fa1; unfold amem_rng in *; lia) | (unfold amem_rng in *; lia) ]).
    (* InflA_Lv6a.ia_lv6_ok: the frame cells 408 (FK), 480 (&mode), 488 (BAD), 504 (mode's shadow address) *)
    destruct (ia_lv6_ok M R FA S FK (ir_have r) 0 RNG G9 G10 G21 ltac:(lia) ltac:(lia) CFK ltac:(lia)
                ltac:(lia) ltac:(lia) AmF Am_S ZS ltac:(fs Fsl) ltac:(fs Fsl) ltac:(fs Fsl) ltac:(fs Fsl)
                (la_map_S _ _ _ HM) Rf Rs Rsh eq_refl) as (R1 & MS1 & B1 & B17 & Fr1).
    destruct (lv_T6A RNG s c r rtw R1 M C FP HM Hlo Hout Hhv Hret ltac:(rewrite (Fr1 9%bv eq_refl); exact G9)
                B17 ltac:(rewrite (Fr1 19%bv eq_refl); exact G19)
                ltac:(rewrite (Fr1 26%bv eq_refl); exact G26)) as (R2 & MS2 & B26 & Fr2).
    exists R2. split; [eapply mstepsF_trans; [exact MS1 | exact MS2]|].
    split; [exact B26|]. split; [rewrite (Fr2 1%bv eq_refl); exact B1|].
    intros q Hq. rewrite (Fr2 q ltac:(eapply reg_in_sub; [| exact Hq]; reflexivity)).
    apply Fr1. eapply reg_in_sub; [| exact Hq]; reflexivity.
  Qed.

  (** updatewindow returned nonzero: state->mode := MEM, Z_MEM_ERROR *)
  Lemma lv_T6fA : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs) (R : bvmap 5 word)
                         (M : word -> option byte) (rv : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) M -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r <= NO -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r < 2 ^ 31 ->
    0 <= rv < 2 ^ 64 -> rv <> 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw rv -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r) ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Lv5a.lv5_RU) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Lv6a.lv6_E) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.MEM)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode s OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.MEM) c r) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8)) (Z_to_le_bytes 4 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.MEM))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_MEM_ERROR /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FK
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [1; 10; 11; 17; 26]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using.
    intros RNG s c r R M rv C FP HM Hput Hhv Hrv Hrv0 G9 G10 G21.
    pose proof (ia_fp_facts v RNG C FP) as (Rfr & Rz & Rs & Rn & Rcs & Rimg & Rzsh & Rsh & Rns).
    pose proof (ia_sep_facts v C)
      as (DZF & DSF & DZS & DNF & DNZ & DNS & Fa1 & Fa2 & Fa3 & Csp & CZ1 & CZ2 & CZ3 & CS1 & CS2 & CS3 & AmFr).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (ia_FK v C) as CFK.
    pose proof (la_fr _ _ _ HM) as (_ & Fsl).
    pose proof (la_sh _ _ _ HM) as (ZS & _).
    assert (Rf : rng RNG FA IA_SLOTS) by (eapply rng_sub; [exact Rfr | lia | lia]).
    assert (AmF : amem_rng FA IA_SLOTS) by (first [ (clear - Am_F Fa1; unfold amem_rng in *; lia) | (clear - AmFr Fa1; unfold amem_rng in *; lia) | (unfold amem_rng in *; lia) ]).
    destruct (ia_lv6_fail M R FA S FK (ir_have r) rv RNG G9 G10 G21 ltac:(lia) ltac:(lia) CFK Hhv Hrv
                ltac:(lia) AmF Am_S ZS ltac:(fs Fsl) ltac:(fs Fsl) ltac:(fs Fsl) ltac:(fs Fsl)
                (la_map_S _ _ _ HM) Rf Rs Rsh Hrv0)
      as (R' & MS & B26 & B1 & B17 & Fr).
    exists R'. split; [exact MS|].
    split; [exact (lmemA_upd_mode v (mkW s c r) M MEM C HM ltac:(cbn [w_r]; exact Hput))|].
    split; [rewrite B26; reflexivity|]. split; [exact B1 | exact Fr].
  Qed.
End LvR4.
End FXG.
