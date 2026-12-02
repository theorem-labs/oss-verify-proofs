(*                      (                  ; the     's        rule (b)): 2 Section lemma(s) pinned with `Proof using`, the exact lists Rocq's Suggest Proof Using reported for the current proofs (      round zsug1). *)
(*                       Both-route DECIMAL check (                   rule):                                      (image upper bounds included) over this text: 0 hits, so no 11-15 image / shadow / .got value remains. *)
(*                      (                          helper;                      ;            row): AU twin by the 11-15 Both
   route (port_r4 +            , retarget_r5 +            ;                          ,                   ), then                 
   (REVIEW decisions / fixed-table aliases / AddrAUo struct names / comment addresses): {}. Dis compare AU r2 vs 17b Both:
   EQUAL up to addresses (                   ,          ; data objects EQUAL). *)
(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* A2 (             )            (RELEASE work,             's cut                                 ): the BOTH image's
   twin of                   (template         ), a MIDDLE text (no machine step of its own: it applies
   Both/J6A/InflA_Lv7a's two walks over the relation).
   WHAT CHANGES AGAINST THE TEMPLATE:
   - the Requires of bound texts take `.Both.`; InflA_LvR5a is NOT Required (the template took one lemma from it,
     amem_rng_sub: the one fact it gave is proved in place), so this text stands on the laid context and my laid
     InflA_Lv6a / InflA_Lv7a only;
   - MOVED REGISTERS in the two lemmas' premises (the both InflA_Lv7a's): NF is in s11 (x27; the template: s9 = x25),
     FK in ra (x1; the template: a0 = x10), the return code in s10 (x26; the template: s7 = x23); x8 = sp and
     x24 = the shadow address of NF stay;
   - NUMBERS: the save area is 672 bytes (the template's 640): the flag byte's premise reads `sp - 672`, and the
     thirteen saved cells are ia_saved's both offsets (664 .. 568), the same addresses sp - 8 .. sp - 104.
   The posts (the stop ra & -2, lv_memE / lv_memEF, sp, a0 = rc, the saved registers, the frame list) are the
   template's, word for word. No premise new in kind. *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_LvR8a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G6 (g-residue,           ): the return block over the relation. From lv6_E with LMEMA, the
   frame's registers and a0 = the fake frame (frame 432, FK; note a0-fk-1700), InflA_Lv7a's walks run with the save
   area's cells taken from LMEMA's iframeA (the caller's registers R0):
   - lv_T7A_real: FK = 0 (the hbuf frame on the real stack): lv_memE;
   - lv_T7A_fake: FK = NF (the hbuf frame is a fake frame; its flag pointer at NF + 56): lv_memEF.
   Both return to the caller's ra with a0 = rc, sp back and every saved register as the caller had it. hbuf's shadow
   being mapped (WNs) and, on the fake path, the flag byte's facts are premises the whole call's entry gives. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Lv6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Lv7a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR0a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section LvR8.
  Variable v : icvA.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation R0 := (ca_R0 v). Local Abbreviation NF := (ca_NF v).
  Local Abbreviation FK := (ca_FK v). Local Abbreviation FA := (fa_ofA (ca_sp v)).

  Local Ltac insv := unfold ia_saved; cbn [In]; repeat (first [left; reflexivity | right]).
  Local Ltac regs_back Hin B1 B8 B9 B18 B19 B20 B21 B22 B23 B24 B25 B26 B27 :=
    unfold ia_saved in Hin; cbn [In] in Hin;
    repeat (destruct Hin as [Hin|Hin];
            [injection Hin as <- <-;
             first [ etransitivity; [exact B1|] | etransitivity; [exact B8|] | etransitivity; [exact B9|]
                   | etransitivity; [exact B18|] | etransitivity; [exact B19|] | etransitivity; [exact B20|]
                   | etransitivity; [exact B21|] | etransitivity; [exact B22|] | etransitivity; [exact B23|]
                   | etransitivity; [exact B24|] | etransitivity; [exact B25|] | etransitivity; [exact B26|]
                   | etransitivity; [exact B27|] ];
             unfold zw; apply Z_to_bv_bv_unsigned |]);
    contradiction.

  (* the save area's cells, the bounds the walks ask, from ictxA / IAFP / LMEMA *)
  Local Ltac pre C FP HM :=
    pose proof (ia_fp_facts v _ C FP) as (Rfr & _ & _ & Rn & _ & _ & _ & _ & Rns);
    pose proof (ia_sep_facts v C) as (_ & _ & _ & DNF & _ & _ & Fa1 & _ & Fa3 & Csp & _ & _ & _ & _ & _ & _ & AmFr);
    pose proof (ia_am v C) as (_ & _ & Am_N & _);
    pose proof (ia_NF v C) as (CN1 & CN2 & CN3);
    pose proof (la_fr _ _ _ HM) as (Fsv & _);
    pose proof (la_map_N _ _ _ HM) as MN; unfold mapped in MN.

  (* the both image (A2           ): NF is in s11 (x27), FK in ra (x1), the return code in s10 (x26); the template had
     them in s9 (x25), a0 (x10), s7 (x23) *)
  Lemma lv_T7A_real : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs) (R : bvmap 5 word)
                             (M : word -> option byte) (rc : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) M -> FK = 0 -> sp < 2 ^ 47 ->
    (forall x : word, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of NF <= bv_unsigned x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of NF + 8 -> M x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of NF) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw NF -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FK ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw rc -> 0 <= rc < 2 ^ 64 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Lv6a.lv6_E) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.land (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 (Z_to_bv 5 1))) (-2))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Lv7a.lv_memE M NF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of NF)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw rc
      /\ (forall r o, In (r, o) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_saved -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' (Z_to_bv 5 r) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 (Z_to_bv 5 r))
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [1; 2; 8; 9; 10; 11; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = false ->
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using.
    intros RNG s c r R M rc C FP HM HK Hsp WNs H8 H24 H27 H1 H26 Hrc.
    pre C FP HM.
    assert (U : forall w : word, 0 <= bv_unsigned w < 2 ^ 64)
      by (intros w; pose proof (bv_unsigned_in_range _ w) as K; unfold bv_modulus in K; exact K).
    (* the both save area: 672 bytes; ia_saved's offsets 664 .. 568 are the cells sp - 8 .. sp - 104 *)
    assert (Sv : forall q o, In (q, o) ia_saved -> cell s6a_segs M (sp + (o - 672)) 8 (bv_unsigned (getr R0 (Z_to_bv 5 q)))).
    { intros q o Hin. replace (sp + (o - 672)) with (sp - IA_SAVE + o) by (unfold IA_SAVE; lia). exact (Fsv q o Hin). }
    assert (AmSv : amem_rng (sp - 672) 672) by (clear - AmFr Fa1 Fa3 Csp; unfold amem_rng in *; lia).
    rewrite HK in H1.
    destruct (ia_lv7_real M R sp NF rc
                (bv_unsigned (getr R0 (Z_to_bv 5 1))) (bv_unsigned (getr R0 (Z_to_bv 5 8)))
                (bv_unsigned (getr R0 (Z_to_bv 5 9))) (bv_unsigned (getr R0 (Z_to_bv 5 18)))
                (bv_unsigned (getr R0 (Z_to_bv 5 19))) (bv_unsigned (getr R0 (Z_to_bv 5 20)))
                (bv_unsigned (getr R0 (Z_to_bv 5 21))) (bv_unsigned (getr R0 (Z_to_bv 5 22)))
                (bv_unsigned (getr R0 (Z_to_bv 5 23))) (bv_unsigned (getr R0 (Z_to_bv 5 24)))
                (bv_unsigned (getr R0 (Z_to_bv 5 25))) (bv_unsigned (getr R0 (Z_to_bv 5 26)))
                (bv_unsigned (getr R0 (Z_to_bv 5 27))) RNG
                H8 H24 H27 H1 H26 ltac:(lia) ltac:(unfold IA_NFR in CN2; lia) Hrc
                ltac:(repeat (apply Forall_cons; [apply U|]); apply Forall_nil)
                ltac:(lia) Am_N AmSv
                (Sv 1 664 ltac:(insv)) (Sv 8 656 ltac:(insv)) (Sv 9 648 ltac:(insv)) (Sv 18 640 ltac:(insv))
                (Sv 19 632 ltac:(insv)) (Sv 20 624 ltac:(insv)) (Sv 21 616 ltac:(insv)) (Sv 22 608 ltac:(insv))
                (Sv 23 600 ltac:(insv)) (Sv 24 592 ltac:(insv)) (Sv 25 584 ltac:(insv)) (Sv 26 576 ltac:(insv))
                (Sv 27 568 ltac:(insv))
                ltac:(intros x Hx; apply MN; unfold IA_NFR; lia) WNs
                ltac:(eapply rng_sub; [exact Rfr | lia | lia]) Rn ltac:(rewrite shadow_of_div; exact Rns))
      as (R' & MS & B1 & B2 & B10 & B8 & B9 & B18 & B19 & B20 & B21 & B22 & B23 & B24 & B25 & B26 & B27 & Fr).
    exists R'. split; [exact MS|]. split; [exact B2|]. split; [exact B10|]. split; [|exact Fr].
    intros q o Hin. regs_back Hin B1 B8 B9 B18 B19 B20 B21 B22 B23 B24 B25 B26 B27.
  Qed.

  Lemma lv_T7A_fake : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs) (R : bvmap 5 word)
                             (M : word -> option byte) (rc flagp : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) M -> FK = NF -> sp < 2 ^ 47 ->
    (forall x : word, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of NF <= bv_unsigned x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of NF + 8 -> M x <> None) ->
    (* the fake frame's flag byte: its pointer at NF + 56, apart from the frame and the save area, mapped, in RNG *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (NF + 56) 8 flagp -> 0 <= flagp < 2 ^ 47 ->
    (flagp + 1 <= sp - 672 \/ sp <= flagp) -> (flagp + 1 <= NF \/ NF + 64 <= flagp) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng flagp 1 ->
    (forall x : word, bv_unsigned x = flagp -> M x <> None) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG flagp 1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of NF) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw NF -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FK ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw rc -> 0 <= rc < 2 ^ 64 ->
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Lv6a.lv6_E) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.land (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 (Z_to_bv 5 1))) (-2))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Lv7a.lv_memEF M NF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of NF) flagp) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw sp /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw rc
      /\ (forall r o, In (r, o) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_saved -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' (Z_to_bv 5 r) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 (Z_to_bv 5 r))
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [1; 2; 8; 9; 10; 11; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = false ->
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using.
    intros RNG s c r R M rc flagp C FP HM HK Hsp WNs C56 Hfl DFS DFN AmL WF Rfl H8 H24 H27 H1 H26 Hrc.
    pre C FP HM.
    assert (U : forall w : word, 0 <= bv_unsigned w < 2 ^ 64)
      by (intros w; pose proof (bv_unsigned_in_range _ w) as K; unfold bv_modulus in K; exact K).
    assert (Sv : forall q o, In (q, o) ia_saved -> cell s6a_segs M (sp + (o - 672)) 8 (bv_unsigned (getr R0 (Z_to_bv 5 q)))).
    { intros q o Hin. replace (sp + (o - 672)) with (sp - IA_SAVE + o) by (unfold IA_SAVE; lia). exact (Fsv q o Hin). }
    assert (AmSv : amem_rng (sp - 672) 672) by (clear - AmFr Fa1 Fa3 Csp; unfold amem_rng in *; lia).
    rewrite HK in H1.
    destruct (ia_lv7_fake M R sp NF rc flagp
                (bv_unsigned (getr R0 (Z_to_bv 5 1))) (bv_unsigned (getr R0 (Z_to_bv 5 8)))
                (bv_unsigned (getr R0 (Z_to_bv 5 9))) (bv_unsigned (getr R0 (Z_to_bv 5 18)))
                (bv_unsigned (getr R0 (Z_to_bv 5 19))) (bv_unsigned (getr R0 (Z_to_bv 5 20)))
                (bv_unsigned (getr R0 (Z_to_bv 5 21))) (bv_unsigned (getr R0 (Z_to_bv 5 22)))
                (bv_unsigned (getr R0 (Z_to_bv 5 23))) (bv_unsigned (getr R0 (Z_to_bv 5 24)))
                (bv_unsigned (getr R0 (Z_to_bv 5 25))) (bv_unsigned (getr R0 (Z_to_bv 5 26)))
                (bv_unsigned (getr R0 (Z_to_bv 5 27))) RNG
                H8 H24 H27 H1 H26 ltac:(lia) ltac:(unfold IA_NFR in CN2; lia) Hfl Hrc
                ltac:(repeat (apply Forall_cons; [apply U|]); apply Forall_nil)
                ltac:(lia) DFS DFN Am_N AmSv AmL C56
                (Sv 1 664 ltac:(insv)) (Sv 8 656 ltac:(insv)) (Sv 9 648 ltac:(insv)) (Sv 18 640 ltac:(insv))
                (Sv 19 632 ltac:(insv)) (Sv 20 624 ltac:(insv)) (Sv 21 616 ltac:(insv)) (Sv 22 608 ltac:(insv))
                (Sv 23 600 ltac:(insv)) (Sv 24 592 ltac:(insv)) (Sv 25 584 ltac:(insv)) (Sv 26 576 ltac:(insv))
                (Sv 27 568 ltac:(insv))
                ltac:(intros x Hx; apply MN; unfold IA_NFR; lia) WNs WF
                ltac:(eapply rng_sub; [exact Rfr | lia | lia]) Rn ltac:(rewrite shadow_of_div; exact Rns) Rfl)
      as (R' & MS & B1 & B2 & B10 & B8 & B9 & B18 & B19 & B20 & B21 & B22 & B23 & B24 & B25 & B26 & B27 & Fr).
    exists R'. split; [exact MS|]. split; [exact B2|]. split; [exact B10|]. split; [|exact Fr].
    intros q o Hin. regs_back Hin B1 B8 B9 B18 B19 B20 B21 B22 B23 B24 B25 B26 B27.
  Qed.
End LvR8.
End FXG.
