(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_LvR8a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G6 (g-residue,           ): the return block over the relation. From lv6_E with LMEMA, the
   frame's registers and a0 = the fake frame (frame 432, FK; note a0-fk-1700), InflA_Lv7a's walks run with the save
   area's cells taken from LMEMA's iframeA (the caller's registers R0):
   - lv_T7A_real: FK = 0 (the hbuf frame on the real stack): lv_memE;
   - lv_T7A_fake: FK = NF (the hbuf frame is a fake frame; its flag pointer at NF + 56): lv_memEF.
   Both return to the caller's ra with a0 = rc, sp back and every saved register as the caller had it. hbuf's shadow
   being mapped (WNs) and, on the fake path, the flag byte's facts are premises the whole call's entry gives. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a InflA_Lv6a InflA_Lv7a InflA_LvR0a InflA_LvR5a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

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

  Lemma lv_T7A_real : forall (RNG : footprint) (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word)
                             (M : word -> option byte) (rc : Z),
    ictxA v -> IAFP v RNG -> LMEMA v (mkW s c r) M -> FK = 0 -> sp < 2 ^ 47 ->
    (forall x : word, shadow_of NF <= bv_unsigned x < shadow_of NF + 8 -> M x <> None) ->
    getr R 8 = zw sp -> getr R 24 = zw (shadow_of NF) -> getr R 25 = zw NF -> getr R 10 = zw FK ->
    getr R 23 = zw rc -> 0 <= rc < 2 ^ 64 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw lv6_E) M s6a_rom)
                 (mkst R' (zw (Z.land (bv_unsigned (getr R0 (Z_to_bv 5 1))) (-2))) (lv_memE M NF (shadow_of NF)) s6a_rom)
      /\ getr R' 2 = zw sp /\ getr R' 10 = zw rc
      /\ (forall r o, In (r, o) ia_saved -> getr R' (Z_to_bv 5 r) = getr R0 (Z_to_bv 5 r))
      /\ (forall q, reg_in q [1; 2; 8; 9; 10; 11; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = false ->
                    getr R' q = getr R q).
  Proof.
    intros RNG s c r R M rc C FP HM HK Hsp WNs H8 H20 H23 H10 H27 Hrc.
    pre C FP HM.
    assert (U : forall w : word, 0 <= bv_unsigned w < 2 ^ 64)
      by (intros w; pose proof (bv_unsigned_in_range _ w) as K; unfold bv_modulus in K; exact K).
    assert (Sv : forall q o, In (q, o) ia_saved -> cell s6a_segs M (sp + (o - 640)) 8 (bv_unsigned (getr R0 (Z_to_bv 5 q)))).
    { intros q o Hin. replace (sp + (o - 640)) with (sp - IA_SAVE + o) by (unfold IA_SAVE; lia). exact (Fsv q o Hin). }
    rewrite HK in H10.
    destruct (ia_lv7_real M R sp NF rc
                (bv_unsigned (getr R0 (Z_to_bv 5 1))) (bv_unsigned (getr R0 (Z_to_bv 5 8)))
                (bv_unsigned (getr R0 (Z_to_bv 5 9))) (bv_unsigned (getr R0 (Z_to_bv 5 18)))
                (bv_unsigned (getr R0 (Z_to_bv 5 19))) (bv_unsigned (getr R0 (Z_to_bv 5 20)))
                (bv_unsigned (getr R0 (Z_to_bv 5 21))) (bv_unsigned (getr R0 (Z_to_bv 5 22)))
                (bv_unsigned (getr R0 (Z_to_bv 5 23))) (bv_unsigned (getr R0 (Z_to_bv 5 24)))
                (bv_unsigned (getr R0 (Z_to_bv 5 25))) (bv_unsigned (getr R0 (Z_to_bv 5 26)))
                (bv_unsigned (getr R0 (Z_to_bv 5 27))) RNG
                H8 H20 H23 H10 H27 ltac:(lia) ltac:(unfold IA_NFR in CN2; lia) Hrc
                ltac:(repeat (apply Forall_cons; [apply U|]); apply Forall_nil)
                ltac:(lia) Am_N
                (amem_rng_sub FA (sp - FA) (sp - 640) 640 AmFr ltac:(lia) ltac:(lia) ltac:(lia))
                (Sv 1 632 ltac:(insv)) (Sv 8 624 ltac:(insv)) (Sv 9 616 ltac:(insv)) (Sv 18 608 ltac:(insv))
                (Sv 19 600 ltac:(insv)) (Sv 20 592 ltac:(insv)) (Sv 21 584 ltac:(insv)) (Sv 22 576 ltac:(insv))
                (Sv 23 568 ltac:(insv)) (Sv 24 560 ltac:(insv)) (Sv 25 552 ltac:(insv)) (Sv 26 544 ltac:(insv))
                (Sv 27 536 ltac:(insv))
                ltac:(intros x Hx; apply MN; unfold IA_NFR; lia) WNs
                ltac:(eapply rng_sub; [exact Rfr | lia | lia]) Rn ltac:(rewrite shadow_of_div; exact Rns))
      as (R' & MS & B1 & B2 & B10 & B8 & B9 & B18 & B19 & B20 & B21 & B22 & B23 & B24 & B25 & B26 & B27 & Fr).
    exists R'. split; [exact MS|]. split; [exact B2|]. split; [exact B10|]. split; [|exact Fr].
    intros q o Hin. regs_back Hin B1 B8 B9 B18 B19 B20 B21 B22 B23 B24 B25 B26 B27.
  Qed.

  Lemma lv_T7A_fake : forall (RNG : footprint) (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word)
                             (M : word -> option byte) (rc flagp : Z),
    ictxA v -> IAFP v RNG -> LMEMA v (mkW s c r) M -> FK = NF -> sp < 2 ^ 47 ->
    (forall x : word, shadow_of NF <= bv_unsigned x < shadow_of NF + 8 -> M x <> None) ->
    (* the fake frame's flag byte: its pointer at NF + 56, apart from the frame and the save area, mapped, in RNG *)
    cell s6a_segs M (NF + 56) 8 flagp -> 0 <= flagp < 2 ^ 47 ->
    (flagp + 1 <= sp - 640 \/ sp <= flagp) -> (flagp + 1 <= NF \/ NF + 64 <= flagp) -> amem_rng flagp 1 ->
    (forall x : word, bv_unsigned x = flagp -> M x <> None) -> rng RNG flagp 1 ->
    getr R 8 = zw sp -> getr R 24 = zw (shadow_of NF) -> getr R 25 = zw NF -> getr R 10 = zw FK ->
    getr R 23 = zw rc -> 0 <= rc < 2 ^ 64 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw lv6_E) M s6a_rom)
                 (mkst R' (zw (Z.land (bv_unsigned (getr R0 (Z_to_bv 5 1))) (-2))) (lv_memEF M NF (shadow_of NF) flagp) s6a_rom)
      /\ getr R' 2 = zw sp /\ getr R' 10 = zw rc
      /\ (forall r o, In (r, o) ia_saved -> getr R' (Z_to_bv 5 r) = getr R0 (Z_to_bv 5 r))
      /\ (forall q, reg_in q [1; 2; 8; 9; 10; 11; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = false ->
                    getr R' q = getr R q).
  Proof.
    intros RNG s c r R M rc flagp C FP HM HK Hsp WNs C56 Hfl DFS DFN AmL WF Rfl H8 H20 H23 H10 H27 Hrc.
    pre C FP HM.
    assert (U : forall w : word, 0 <= bv_unsigned w < 2 ^ 64)
      by (intros w; pose proof (bv_unsigned_in_range _ w) as K; unfold bv_modulus in K; exact K).
    assert (Sv : forall q o, In (q, o) ia_saved -> cell s6a_segs M (sp + (o - 640)) 8 (bv_unsigned (getr R0 (Z_to_bv 5 q)))).
    { intros q o Hin. replace (sp + (o - 640)) with (sp - IA_SAVE + o) by (unfold IA_SAVE; lia). exact (Fsv q o Hin). }
    rewrite HK in H10.
    destruct (ia_lv7_fake M R sp NF rc flagp
                (bv_unsigned (getr R0 (Z_to_bv 5 1))) (bv_unsigned (getr R0 (Z_to_bv 5 8)))
                (bv_unsigned (getr R0 (Z_to_bv 5 9))) (bv_unsigned (getr R0 (Z_to_bv 5 18)))
                (bv_unsigned (getr R0 (Z_to_bv 5 19))) (bv_unsigned (getr R0 (Z_to_bv 5 20)))
                (bv_unsigned (getr R0 (Z_to_bv 5 21))) (bv_unsigned (getr R0 (Z_to_bv 5 22)))
                (bv_unsigned (getr R0 (Z_to_bv 5 23))) (bv_unsigned (getr R0 (Z_to_bv 5 24)))
                (bv_unsigned (getr R0 (Z_to_bv 5 25))) (bv_unsigned (getr R0 (Z_to_bv 5 26)))
                (bv_unsigned (getr R0 (Z_to_bv 5 27))) RNG
                H8 H20 H23 H10 H27 ltac:(lia) ltac:(unfold IA_NFR in CN2; lia) Hfl Hrc
                ltac:(repeat (apply Forall_cons; [apply U|]); apply Forall_nil)
                ltac:(lia) DFS DFN Am_N
                (amem_rng_sub FA (sp - FA) (sp - 640) 640 AmFr ltac:(lia) ltac:(lia) ltac:(lia)) AmL C56
                (Sv 1 632 ltac:(insv)) (Sv 8 624 ltac:(insv)) (Sv 9 616 ltac:(insv)) (Sv 18 608 ltac:(insv))
                (Sv 19 600 ltac:(insv)) (Sv 20 592 ltac:(insv)) (Sv 21 584 ltac:(insv)) (Sv 22 576 ltac:(insv))
                (Sv 23 568 ltac:(insv)) (Sv 24 560 ltac:(insv)) (Sv 25 552 ltac:(insv)) (Sv 26 544 ltac:(insv))
                (Sv 27 536 ltac:(insv))
                ltac:(intros x Hx; apply MN; unfold IA_NFR; lia) WNs WF
                ltac:(eapply rng_sub; [exact Rfr | lia | lia]) Rn ltac:(rewrite shadow_of_div; exact Rns) Rfl)
      as (R' & MS & B1 & B2 & B10 & B8 & B9 & B18 & B19 & B20 & B21 & B22 & B23 & B24 & B25 & B26 & B27 & Fr).
    exists R'. split; [exact MS|]. split; [exact B2|]. split; [exact B10|]. split; [|exact Fr].
    intros q o Hin. regs_back Hin B1 B8 B9 B18 B19 B20 B21 B22 B23 B24 B25 B26 B27.
  Qed.
End LvR8.
End FXG.
