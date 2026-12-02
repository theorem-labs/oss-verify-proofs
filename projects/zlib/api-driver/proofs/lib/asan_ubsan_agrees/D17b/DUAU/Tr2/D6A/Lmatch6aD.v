(* AU port of the 11-15 text D17b/Both/D6A/Lmatch6aD.v (md5         ): module paths and names by the port rules; image
   literals by AddrAU name. Proof using pins: 6. *)
(*            (shared C5               , rules                ):                              ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    (ASan longest_match,          ): part D, the proof of LmatchApi6a.longest_match_run6aF: one
   trip of the chain loop (body, compare loop, length, match_start store and nice break, next entry), the loop over
   the chain by lm_fuel, and the theorem (part A's prologue, the loop, part C's epilogue). D6U/Lmatch6u_run's trip /
   chain_loop / longest_match_correct with the ASan registers: cur a1 (11), best t5 (30), scan_end s0 (8), scan_end1
   t4 (29), chain s2 (18), limit t6 (31); nice lives in the frame (nicev).
   r1 (unit-d, with part A's S17 fix): the Zify override Local, so it does not reach the files that require this one. *)
(* BOTH twin (                       ; start bytes: the ASan text above,                            ): the same
   composition over the both parts. The both registers: cur a1 (11), best_len a2 (12), scan_end s4 (20), scan_end1
   s0 (8), chain_length s1 (9), limit t5 (30), strend t6 (31); scan ra (1), scan + 1 a3 (13), ~window s2 (18), the
   UBSan constants s5 = -1 (21) / s6 = -3 (22), the two scan shadows s8 / s11 (24 / 27), window s10 (26), prev t2 (7),
   w_mask t3 (28). nice and lookahead live in the frame (nicev, the lookahead spill); the clamp to lookahead is the
   epilogue's (part C's exit_stepA), so a trip leaves best_len as the model's best'. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateLz LmatchModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import LmatchApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Lmatch6aA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Lmatch6aB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Lmatch6aC.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

Lemma reg_in_app_false : forall r l1 l2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r l1 = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r l2 = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r (l1 ++ l2) = false.
Proof.
  intros r l1 l2 H1 H2. induction l1 as [|x t IH]; cbn [reg_in app] in *; [exact H2|].
  apply orb_false_elim in H1 as [H1a H1b]. rewrite H1a, (IH H1b). reflexivity.
Qed.

Lemma reg_in_true_In : forall r l, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r l = true -> In r l.
Proof.
  intros r l. induction l as [|x t IH]; cbn [reg_in In]; intros H; [discriminate|].
  apply orb_prop in H as [H|H]; [left | right; exact (IH H)].
  unfold bv_eqb in H. apply Z.eqb_eq in H. symmetry. apply bv_eq. exact H.
Qed.

(* lm_visited starts with cur, whatever the fuel (U's lm_visited_hd) *)
Lemma lm_visited_hdA : forall s cur, exists l, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.lm_visited s cur = cur :: l.
Proof.
  intros s cur. unfold lm_visited. cbv zeta.
  match goal with |- exists l, lm_curs ?n _ _ _ _ _ _ _ _ = _ => destruct n; eexists; reflexivity end.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variables (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (mem : word -> option byte) (S sp : Z) (p : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.ds_ptrs) (ds : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (ra : word).
Hypothesis HA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.LMA RNG mem S sp p ds ra.
Local Abbreviation W := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_window p).
Local Abbreviation PV := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p).
Local Abbreviation w := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window ds).
Local Abbreviation pv := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev ds).
Local Abbreviation WL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window ds)).
Local Abbreviation PL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev ds)).
Local Abbreviation strstart := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart ds).
Local Abbreviation strend := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart ds + 258).
Local Abbreviation LINV := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.LINVa mem S sp ds).
Local Abbreviation clampA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aC.clampA ds).

Let Hwb := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.lma_wb _ _ _ _ _ _ _ HA.
Let Hpb := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.lma_pb _ _ _ _ _ _ _ HA.
Let Hstr := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.lma_str _ _ _ _ _ _ _ HA.
Let Hwm := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.lma_wm _ _ _ _ _ _ _ HA.

Local Ltac via1 Ha H :=
  lazymatch type of H with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr _ ?r = _ => rewrite (Ha r eq_refl); exact H end.
Local Ltac via2 Hb Ha H :=
  lazymatch type of H with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr _ ?r = _ => rewrite (Hb r eq_refl), (Ha r eq_refl); exact H end.

Definition trip_clobA : list reg := [5; 6; 8; 9; 10; 11; 12; 14; 15; 16; 19; 20; 25; 29]%bv.

Lemma nicev_range : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.nicev ds <= 258.
Proof using HA.
  pose proof (lma_look _ _ _ _ _ _ _ HA). pose proof (lma_nice _ _ _ _ _ _ _ HA).
  unfold nicev. destruct (Z.ltb_spec (ds_lookahead ds) (ds_nice_match ds)); lia.
Qed.

(* the registers a trip reads and keeps *)
Local Abbreviation TREGS regs :=
  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + strstart) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + strstart + 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.lxor W (-1)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (-1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (-3)
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((W + strstart) / 2 ^ 3 + 2147450880)
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((W + strstart + 1) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw W
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (sp - 160) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_mask ds) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw PV
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (W + strstart + 258)) (only parsing).

Lemma TREGS_keep : forall regs R,
  TREGS regs -> (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r trip_clobA = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r) -> TREGS R.
Proof using .
  intros regs R (B1 & B13 & B17 & B18 & B21 & B22 & B24 & B27 & B26 & B2 & B28 & B7 & B31) Hfr.
  repeat split; [via1 Hfr B1 | via1 Hfr B13 | via1 Hfr B17 | via1 Hfr B18 | via1 Hfr B21 | via1 Hfr B22
                | via1 Hfr B24 | via1 Hfr B27 | via1 Hfr B26 | via1 Hfr B2 | via1 Hfr B28 | via1 Hfr B7
                | via1 Hfr B31].
Qed.

(** * One trip of the chain loop: f + 0x25c to f + 0x25c (go on) or the epilogue's entry (f + 0x77c) *)
Lemma tripA : forall regs m ms sv cur best chain se se1 limit,
  LINV m ms sv -> TREGS regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cur -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw best -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw se -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw se1 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw limit -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 chain) ->
  1 <= cur < strstart -> 0 <= best <= 258 -> 0 <= chain < 2 ^ 32 -> 0 <= se < 256 -> 0 <= se1 < 256 ->
  0 <= limit < 2 ^ 31 ->
  let '(s', best', se1', se', cur', chain', cont) :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.longest_match_body (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_match_start ds ms) cur chain best (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.nicev ds) limit se1 se in
  exists R m' ms',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_longest_match + 0x25c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if cont then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_longest_match + 0x25c)) : word)
                   else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_longest_match + 0x77c)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ LINV m' ms' sv /\ s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_match_start ds ms'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cur' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw best'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 chain')
    /\ (cont = true -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw se' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw se1')
    /\ 0 <= best' <= 258 /\ 0 <= se' < 256 /\ 0 <= se1' < 256 /\ 0 <= cur' < 2 ^ 31
    /\ (cont = true -> 1 <= chain' < 2 ^ 32 /\ chain' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap32 (chain - 1) /\ 1 <= cur')
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r trip_clobA = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using Hpb Hstr Hwb Hwm.
  intros regs m ms sv cur best chain se se1 limit HI HT H11 H12 H20 H8 H30 H9 Hcur Hbest Hch Hse Hse1 Hlim.
  pose proof HT as (H1 & H13 & H17 & H18 & H21 & H22 & H24 & H27 & H26 & H2 & H28 & H7 & H31).
  pose proof nicev_range as Hnice0.
  pose proof (body_stepA RNG mem S sp p ds ra HA regs m ms sv cur best se se1 HI H1 H11 H12 H8 H20 H13 H17 H18
                H21 H22 H24 H27 H26 H2 Hcur Hbest Hse Hse1) as HB.
  cbn zeta in HB. destruct HB as (R1 & Hms1 & HC & Hfr1).
  unfold longest_match_body, MAX_MATCH. cbv zeta. rewrite ?sms_window, ?sms_strstart.
  pose proof (land_upper_both cur (ds_w_mask ds) ltac:(lia) ltac:(lia)) as Hl.
  assert (Hwm' : 0 <= Z.land cur (ds_w_mask ds) < PL) by lia.
  pose proof (Hpb _ Hwm') as Hcur'.
  destruct (negb (arr_get w (cur + best) =? se) || negb (arr_get w (cur + best - 1) =? se1)
            || negb (arr_get w cur =? arr_get w strstart)
            || negb (arr_get w (cur + 1) =? arr_get w (strstart + 1))) eqn:Hrej.
  - (* a reject: the next chain entry *)
    cbv beta iota zeta. rewrite ?sms_prev, ?sms_w_mask.
    destruct (next_stepA RNG mem S sp p ds ra HA R1 m ms sv cur chain limit HI
                ltac:(via1 Hfr1 H11) ltac:(via1 Hfr1 H28) ltac:(via1 Hfr1 H7) ltac:(via1 Hfr1 H17)
                ltac:(via1 Hfr1 H30) ltac:(via1 Hfr1 H9) ltac:(lia) Hch Hlim)
      as (R2 & Hms2 & A11 & A9 & Hfr2).
    destruct (Z.ltb_spec limit (arr_get pv (Z.land cur (ds_w_mask ds)))) as [Cl|Cl];
      [destruct (Z.eqb_spec (wrap32 (chain - 1)) 0) as [Cz|Cz]|]; cbn [andb negb] in Hms2, A9 |- *;
      cbv beta iota zeta.
    all: exists R2, m, ms.
    all: split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2] |].
    all: split; [exact HI|]. all: split; [reflexivity|].
    all: split; [exact A11|]. all: split; [via2 Hfr2 Hfr1 H12|]. all: split; [exact A9|].
    all: split; [first [discriminate | intros _; split; [via2 Hfr2 Hfr1 H20 | via2 Hfr2 Hfr1 H8]] |].
    all: split; [lia|]. all: split; [lia|]. all: split; [lia|]. all: split; [lia|].
    all: split; [first [discriminate | intros _; pose proof (wrap32_range (chain - 1)); lia] |].
    all: intros r Hr; rewrite (Hfr2 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity);
         rewrite (Hfr1 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity); reflexivity.
  - (* the compare loop, then the length *)
    destruct (HC eq_refl) as (A25 & A15).
    destruct (cmp_loopA RNG mem S sp p ds ra HA 33 R1 m ms sv 0 cur HI
                ltac:(via1 Hfr1 H1) A25 A15 ltac:(via1 Hfr1 H17) ltac:(via1 Hfr1 H21) ltac:(via1 Hfr1 H22)
                ltac:(lia) ltac:(reflexivity) ltac:(change (Z.of_nat 33) with 33; lia) ltac:(lia))
      as (R2 & Hms2 & B10 & Hfr2).
    pose proof (lm_cmp_loop_bound 33 w (strstart + 0 + 2) (cur + 0 + 2) (strstart + 258) ltac:(lia)
                  ltac:(replace (strstart + 258 - (strstart + 0 + 2)) with 256 by lia; reflexivity)) as Hsc'.
    replace (strstart + 2) with (strstart + 0 + 2) by lia. replace (cur + 2) with (cur + 0 + 2) by lia.
    set (scan' := lm_cmp_loop 33 w (strstart + 0 + 2) (cur + 0 + 2) (strstart + 258)) in *.
    replace (258 - (strstart + 258 - scan')) with (scan' - strstart) by lia.
    cbn zeta in Hms2, B10.
    assert (Hfr21 : forall r : reg, reg_in r [5; 6; 10; 14; 15; 16; 19; 25; 29]%bv = false ->
                    getr R2 r = getr regs r).
    { intros r Hr. rewrite (Hfr2 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity).
      apply Hfr1. eapply reg_in_sub; [| exact Hr]; reflexivity. }
    destruct (x1_stepA RNG mem S sp p ds ra HA R2 m ms sv scan' HI
                B10 ltac:(via1 Hfr21 H31) ltac:(via1 Hfr21 H2) ltac:(lia))
      as (R3 & Hms3 & C5 & Hfr3).
    assert (Hfr31 : forall r : reg, reg_in r [5; 6; 10; 14; 15; 16; 19; 25; 29]%bv = false ->
                    getr R3 r = getr regs r).
    { intros r Hr. rewrite (Hfr3 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity). apply Hfr21. exact Hr. }
    destruct (x2_stepA RNG mem S sp p ds ra HA R3 m ms sv cur best (scan' - strstart) HI
                C5 ltac:(via1 Hfr31 H12) ltac:(via1 Hfr31 H11) ltac:(via1 Hfr31 H1)
                ltac:(via1 Hfr31 H17) ltac:(via1 Hfr31 H2) ltac:(lia) Hbest ltac:(lia))
      as (R4 & Hms4 & D12 & DE & DK & Hfr4).
    assert (Hfr41 : forall r : reg, reg_in r [5; 6; 8; 10; 12; 14; 15; 16; 19; 20; 25; 29]%bv = false ->
                    getr R4 r = getr regs r).
    { intros r Hr. rewrite (Hfr4 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity).
      apply Hfr31. eapply reg_in_sub; [| exact Hr]; reflexivity. }
    destruct (Z.ltb_spec best (scan' - strstart)) as [Cb|Cb]; cbn [andb negb] in Hms4, D12, DE |- *.
    + (* a longer match: match_start := cur, then the nice break or the new scan_end1 / scan_end *)
      rewrite ?set_ms_twice.
      set (m2 := wbytes m (zw (S + 176)) (Z_to_le_bytes 4 cur)) in *.
      pose proof (LINV_write_ms RNG mem S sp p ds ra HA m ms sv cur HI) as HI2. fold m2 in HI2.
      pose proof (Hwb (strstart + (scan' - strstart)) ltac:(lia)) as Hr1.
      pose proof (Hwb (strstart + (scan' - strstart) - 1) ltac:(lia)) as Hr2.
      destruct (Z.leb_spec (nicev ds) (scan' - strstart)) as [Cn|Cn]; cbn [andb negb] in Hms4, D12, DE |- *.
      * (* the nice break *)
        cbv beta iota zeta.
        exists R4, m2, cur.
        split; [eapply mstepsF_trans; [exact Hms1 | eapply mstepsF_trans; [exact Hms2 |
                eapply mstepsF_trans; [exact Hms3 | exact Hms4]]] |].
        split; [exact HI2|]. split; [reflexivity|].
        split; [via1 Hfr41 H11|]. split; [exact D12|]. split; [via1 Hfr41 H9|].
        split; [discriminate|].
        split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [discriminate|].
        intros r Hr; apply Hfr41; eapply reg_in_sub; [| exact Hr]; reflexivity.
      * (* the new scan_end1 / scan_end, then the next chain entry *)
        destruct (DE eq_refl eq_refl) as [D8 D20].
        cbv beta iota zeta. rewrite ?sms_prev, ?sms_w_mask.
        destruct (next_stepA RNG mem S sp p ds ra HA R4 m2 cur sv cur chain limit HI2
                    ltac:(via1 Hfr41 H11) ltac:(via1 Hfr41 H28) ltac:(via1 Hfr41 H7) ltac:(via1 Hfr41 H17)
                    ltac:(via1 Hfr41 H30) ltac:(via1 Hfr41 H9) ltac:(lia) Hch Hlim)
          as (R5 & Hms5 & E11 & E9 & Hfr5).
        destruct (Z.ltb_spec limit (arr_get pv (Z.land cur (ds_w_mask ds)))) as [Cl|Cl];
          [destruct (Z.eqb_spec (wrap32 (chain - 1)) 0) as [Cz|Cz]|]; cbn [andb negb] in Hms5, E9 |- *;
          cbv beta iota zeta.
        all: exists R5, m2, cur.
        all: split; [eapply mstepsF_trans; [exact Hms1 | eapply mstepsF_trans; [exact Hms2 |
                     eapply mstepsF_trans; [exact Hms3 | eapply mstepsF_trans; [exact Hms4 | exact Hms5]]]] |].
        all: split; [exact HI2|]. all: split; [reflexivity|].
        all: split; [exact E11|]. all: split; [via1 Hfr5 D12|]. all: split; [exact E9|].
        all: split; [first [discriminate | intros _; split; [via1 Hfr5 D20 | via1 Hfr5 D8]] |].
        all: split; [lia|]. all: split; [lia|]. all: split; [lia|]. all: split; [lia|].
        all: split; [first [discriminate | intros _; pose proof (wrap32_range (chain - 1)); lia] |].
        all: intros r Hr; rewrite (Hfr5 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity);
             apply Hfr41; eapply reg_in_sub; [| exact Hr]; reflexivity.
    + (* no longer: the next chain entry (x2 wrote no register on this path) *)
      assert (Hfr41n : forall r : reg, reg_in r [5; 6; 10; 14; 15; 16; 19; 25; 29]%bv = false ->
                       getr R4 r = getr regs r).
      { intros r Hr. rewrite (DK eq_refl r). apply Hfr31. exact Hr. }
      clear Hfr41. rename Hfr41n into Hfr41.
      cbv beta iota zeta. rewrite ?sms_prev, ?sms_w_mask.
      destruct (next_stepA RNG mem S sp p ds ra HA R4 m ms sv cur chain limit HI
                  ltac:(via1 Hfr41 H11) ltac:(via1 Hfr41 H28) ltac:(via1 Hfr41 H7) ltac:(via1 Hfr41 H17)
                  ltac:(via1 Hfr41 H30) ltac:(via1 Hfr41 H9) ltac:(lia) Hch Hlim)
        as (R5 & Hms5 & E11 & E9 & Hfr5).
      destruct (Z.ltb_spec limit (arr_get pv (Z.land cur (ds_w_mask ds)))) as [Cl|Cl];
        [destruct (Z.eqb_spec (wrap32 (chain - 1)) 0) as [Cz|Cz]|]; cbn [andb negb] in Hms5, E9 |- *;
        cbv beta iota zeta.
      all: exists R5, m, ms.
      all: split; [eapply mstepsF_trans; [exact Hms1 | eapply mstepsF_trans; [exact Hms2 |
                   eapply mstepsF_trans; [exact Hms3 | eapply mstepsF_trans; [exact Hms4 | exact Hms5]]]] |].
      all: split; [exact HI|]. all: split; [reflexivity|].
      all: split; [exact E11|]. all: split; [via1 Hfr5 D12|]. all: split; [exact E9|].
      all: split; [first [discriminate | intros _; split; [via2 Hfr5 Hfr41 H20 | via2 Hfr5 Hfr41 H8]] |].
      all: split; [lia|]. all: split; [lia|]. all: split; [lia|]. all: split; [lia|].
      all: split; [first [discriminate | intros _; pose proof (wrap32_range (chain - 1)); lia] |].
      all: intros r Hr; rewrite (Hfr5 r) by (eapply reg_in_sub; [| exact Hr]; reflexivity);
           apply Hfr41; eapply reg_in_sub; [| exact Hr]; reflexivity.
Qed.

(** * The chain loop: trips until one stops, by lm_fuel *)
Lemma chain_loopA : forall n regs m ms sv cur best chain se se1 limit,
  LINV m ms sv -> TREGS regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cur -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw best -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw se -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw se1 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw limit -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 chain) ->
  1 <= cur -> 0 <= best <= 258 -> 0 <= chain < 2 ^ 32 -> 0 <= se < 256 -> 0 <= se1 < 256 ->
  0 <= limit < 2 ^ 31 -> (if chain =? 0 then 4294967296 else chain) <= Z.of_nat n ->
  Forall (fun c => 0 <= c < strstart) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.lm_curs n (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_match_start ds ms) cur chain best (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.nicev ds) limit se1 se) ->
  let '(s', best') := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.longest_match_loop n (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_match_start ds ms) cur chain best (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.nicev ds) limit se1 se in
  exists R m' ms',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_longest_match + 0x25c)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_longest_match + 0x77c)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ LINV m' ms' sv /\ s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_match_start ds ms'
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw best' /\ 0 <= best' <= 258
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r trip_clobA = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using Hpb Hstr Hwb Hwm.
  induction n as [|n IH]; intros regs m ms sv cur best chain se se1 limit HI HT H11 H12 H20 H8 H30 H9
    Hcur1 Hbest Hch Hse Hse1 Hlim Hfuel Hcurs;
    [destruct (lm_fuel_posA chain ltac:(lia) Hfuel)|].
  cbn [lm_curs] in Hcurs. pose proof (Forall_inv Hcurs) as Hcur. cbn beta in Hcur.
  pose proof (Forall_inv_tail Hcurs) as Hcurs'. clear Hcurs.
  pose proof (tripA regs m ms sv cur best chain se se1 limit HI HT H11 H12 H20 H8 H30 H9 ltac:(lia) Hbest Hch Hse Hse1
                Hlim) as HTr.
  cbn [longest_match_loop]. revert HTr Hcurs'.
  destruct (longest_match_body (set_match_start ds ms) cur chain best (nicev ds) limit se1 se)
    as [[[[[[s1 b1] se1'] se'] cur'] ch'] cont].
  intros HTr Hcurs'.
  destruct HTr as (R1 & m1 & ms1 & Hms1 & HI1 & -> & A11 & A12 & A9 & ASE & Hb1 & Hse' & Hse1' & Hcur'0 & Hch'
                  & Hfr1).
  destruct cont.
  - specialize (Hch' eq_refl). destruct (ASE eq_refl) as [A20 A8].
    specialize (IH R1 m1 ms1 sv cur' b1 ch' se' se1' limit HI1 (TREGS_keep regs R1 HT Hfr1)
                  A11 A12 A20 A8 ltac:(via1 Hfr1 H30) A9
                  ltac:(lia) Hb1 ltac:(lia) Hse' Hse1' Hlim
                  (lm_fuel_nextA chain ch' n Hch ltac:(lia) ltac:(lia) Hfuel) Hcurs').
    destruct (longest_match_loop n (set_match_start ds ms1) cur' ch' b1 (nicev ds) limit se1' se') as [s' best'].
    destruct IH as (R2 & m2 & ms2 & Hms2 & HI2 & -> & B12 & Hb2 & Hfr2).
    exists R2, m2, ms2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2] |].
    split; [exact HI2|]. split; [reflexivity|]. split; [exact B12|]. split; [exact Hb2|].
    intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
  - exists R1, m1, ms1. split; [exact Hms1|]. split; [exact HI1|]. split; [reflexivity|].
    split; [exact A12|]. split; [exact Hb1|]. exact Hfr1.
Qed.

(** * match_start is the one scalar the run writes *)
Lemma ds6a_finalA : forall m' ms', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Lmatch6aA.LFa S sp) mem m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' (S + 176) 4 ms' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DS6a.ds6a_scalars m' S p (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_match_start ds ms').
Proof using HA.
  intros m' ms' Hag Hc.
  pose proof (lma_sc _ _ _ _ _ _ _ HA) as Hsc. pose proof (lma_S _ _ _ _ _ _ _ HA) as HS.
  pose proof (lma_dspS _ _ _ _ _ _ _ HA) as DspS. unfold LM_FRAME6a, ds6a_SIZE in HS, DspS.
  unfold ds6a_scalars in *.
  refine (fields_agree_field s6a_segs (LFa S sp) mem m' S ds6a_layout (ds6a_vals ds p S) ds6a_SIZE 28 176 4%nat ms'
           Hsc eq_refl ltac:(vm_compute; reflexivity) ds6a_layout_within Hag _ Hc ltac:(lia)
           ltac:(unfold ds6a_SIZE; lia)).
  unfold LFa, ds6a_SIZE. cbn [in_franges]. intros x Hx HxS. lia.
Qed.

(** * The run: the prologue, the chain loop, the epilogue *)
Lemma lm_correctA : forall regs cur,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = ra -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw cur ->
  1 <= cur < 2 ^ 31 -> Forall (fun c => 0 <= c < strstart) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.lm_visited ds cur) ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.LmatchApi6a.A6A_LONGEST_MATCH) mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ra m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (snd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.longest_match ds cur))
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.LmatchApi6a.LM_CLOB6a = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DS6a.ds6a_scalars m' S p (fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.longest_match ds cur))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.LmatchApi6a.LM_FRAME6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.LmatchApi6a.LM_FRAME6a); (S + 176, 4)] mem m'
    /\ (forall x, mem x <> None -> m' x <> None).
Proof using Hpb Hstr Hwb Hwm.
  intros regs cur H1 H2 H10 H11 Hcur Hvis.
  pose proof (lma_pl _ _ _ _ _ _ _ HA) as Hpl. pose proof (lma_look _ _ _ _ _ _ _ HA) as Hlook.
  pose proof (lma_chain _ _ _ _ _ _ _ HA) as Hch0. pose proof (lma_wsz _ _ _ _ _ _ _ HA) as Hwsz.
  assert (Hst1 : 1 <= strstart).
  { destruct (lm_visited_hdA ds cur) as [lv Elv]. pose proof Hvis as Hv. rewrite Elv in Hv.
    apply Forall_inv in Hv. cbn beta in Hv. lia. }
  pose proof (prologue_stepA RNG mem S sp p ds ra HA regs cur H10 H11 H2 ltac:(lia) Hst1) as HP.
  cbv zeta in HP.
  destruct HP as (R1 & M1 & Hms1 & HI1 & A1 & A7 & A8 & A9 & A12 & A13 & A17 & A18 & A20 & A21 & A22 & A24 & A26
                  & A27 & A28 & A30 & A31 & A2 & Hfr1).
  unfold lm_visited, MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH, NIL in Hvis. cbv zeta in Hvis.
  replace (ds_w_size ds - (258 + 3 + 1)) with (ds_w_size ds - 262) in Hvis by lia.
  unfold longest_match, MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH, NIL. cbv zeta.
  replace (ds_w_size ds - (258 + 3 + 1)) with (ds_w_size ds - 262) by lia.
  set (chain := if ds_good_match ds <=? ds_prev_length ds
                then Z.shiftr (ds_max_chain_length ds) 2 else ds_max_chain_length ds) in *.
  set (limit := if ds_w_size ds - 262 <? strstart then strstart - (ds_w_size ds - 262) else 0) in *.
  change (if ds_lookahead ds <? ds_nice_match ds then ds_lookahead ds else ds_nice_match ds) with (nicev ds)
    in Hvis |- *.
  assert (Hchain' : 0 <= chain < 2 ^ 31).
  { subst chain. destruct (ds_good_match ds <=? ds_prev_length ds); [|lia].
    rewrite Z.shiftr_div_pow2 by lia. split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; lia. }
  assert (Hlim' : 0 <= limit < 2 ^ 31) by (subst limit; destruct (Z.ltb_spec (ds_w_size ds - 262) strstart); lia).
  pose proof (Hwb (strstart + ds_prev_length ds) ltac:(lia)) as Hse.
  pose proof (Hwb (strstart + ds_prev_length ds - 1) ltac:(lia)) as Hse1.
  assert (HT1 : TREGS R1) by (repeat split; assumption).
  pose proof (chain_loopA (lm_fuel chain) R1 M1 (ds_match_start ds) (svA_of regs) cur (ds_prev_length ds) chain
                (arr_get w (strstart + ds_prev_length ds)) (arr_get w (strstart + ds_prev_length ds - 1)) limit HI1
                HT1 ltac:(via1 Hfr1 H11) A12 A20 A8 A30
                ltac:(rewrite szwrap32_small by lia; exact A9)
                ltac:(lia) Hpl ltac:(lia) Hse Hse1 Hlim' (lm_fuel_geA chain ltac:(lia))) as HL.
  rewrite (set_ms_self ds) in HL. specialize (HL Hvis).
  rewrite lm_trips_fuel.
  destruct (longest_match_loop (lm_fuel chain) ds cur chain (ds_prev_length ds) (nicev ds) limit
              (arr_get w (strstart + ds_prev_length ds - 1)) (arr_get w (strstart + ds_prev_length ds)))
    as [s' best'].
  destruct HL as (R2 & m2 & ms2 & Hms2 & HI2 & Es' & B12 & Hb2 & Hfr2).
  destruct (exit_stepA RNG mem S sp p ds ra HA R2 m2 ms2 (svA_of regs) best' HI2 (svA_of_ok regs)
              ltac:(unfold svA_of; cbn [a1]; rewrite H1; reflexivity) B12 ltac:(via1 Hfr2 A2) ltac:(lia))
    as (R3 & Hms3 & C10 & C1 & C8 & C9 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25 & C26 & C27 & C2 & Hfr3).
  exists R3, m2.
  replace (zw A6A_LONGEST_MATCH) with ((waddr! AddrAU.f_longest_match) : word) by (apply bv_eq; reflexivity).
  rewrite Es'. rewrite !sms_lookahead.
  split; [eapply mstepsF_trans; [exact Hms1 | eapply mstepsF_trans; [exact Hms2 | exact Hms3]] |].
  split.
  { rewrite C10. unfold Lmatch6aC.clampA.
    destruct (Z.leb_spec best' (ds_lookahead ds)), (Z.ltb_spec best' (ds_lookahead ds)); cbn [snd]; f_equal; lia. }
  split.
  { (* ra, sp, s0 - s11 are restored by the epilogue; the rest no step writes *)
    intros r Hr. destruct (reg_in r [1; 2; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv) eqn:E.
    - apply reg_in_true_In in E. cbn [In] in E.
      destruct E as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]]]]].
      all: first [ rewrite C2, H2; reflexivity
                 | match goal with Hc : getr ?R ?r = zw (_ (svA_of _)) |- getr ?R ?r = _ => rewrite Hc end;
                   unfold svA_of; cbn [a1 a8 a9 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27]; apply zw_u ].
    - pose proof (reg_in_app_false r _ _ E Hr) as E2.
      rewrite (Hfr3 r) by (eapply reg_in_sub; [| exact E2]; reflexivity).
      rewrite (Hfr2 r) by (eapply reg_in_sub; [| exact E2]; reflexivity).
      apply Hfr1. eapply reg_in_sub; [| exact E2]; reflexivity. }
  destruct HI2 as (Hag2 & Hcms2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hgr2).
  split.
  { replace (fst (if best' <=? ds_lookahead ds then (set_match_start ds ms2, best')
                  else (set_match_start ds ms2, ds_lookahead ds))) with (set_match_start ds ms2)
      by (destruct (best' <=? ds_lookahead ds); reflexivity).
    apply ds6a_finalA; assumption. }
  split; [exact Hag2 | exact Hgr2].
Qed.

End Walk.

(** * LmatchApi6a.longest_match_run6aF *)
Theorem longest_match_run6aF_proof : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.LmatchApi6a.longest_match_run6aF.
Proof.
  unfold longest_match_run6aF.
  intros RNG mem S sp p ds ra regs cur Hret Hsc Hwin Hprev Hwb Hpb HS HW HPV HS8 HPV2 DspS DspW DspP DSW DSP Hmsp
         HmS Hstr Hwm Hpl Hnice Hlook Hgood Hchain Hwsz Hrt HzS HzW HzP HaS HaW HaP Hhi1 Hhi2 H1 H2 H10 H11 Hcur Hvis
         Hri Hrf HrS HrSs HrW HrWs HrP HrPs.
  exact (lm_correctA RNG mem S sp p ds ra
           (Build_LMA RNG mem S sp p ds ra Hret Hsc Hwin Hprev Hwb Hpb HS HW HPV HS8 HPV2 DspS DspW DspP DSW DSP Hmsp
              HmS Hstr Hwm Hpl Hnice Hlook Hgood Hchain Hwsz Hrt HzS HzW HzP HaS HaW HaP (conj Hhi1 Hhi2) Hri Hrf HrS
              HrSs HrW HrWs HrP HrPs)
           regs cur H1 H2 H10 H11 Hcur Hvis).
Qed.

End FXG.
