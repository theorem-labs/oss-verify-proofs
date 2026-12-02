(*                      (             ): AU arm 10's COMBINED call piece au10_zf (target_run+0x1cb0 .. the jal deflate at
   +0x1df4), the twin of          's AU_A20_walk1.au20_zf (the form AU_A20's head ends in): my pieces au10_c1 (                ),
   au10_c2 (walkC2), au10_c3a / au10_c3b (walkC3) and au10_c4 (walkP) chained, the stores' munches joined into the one list
   [(pv, pv + 12); (pv + 24, pv + 36); (SB + 136, SB + 176); (SB + 232, SB + 240)], and the stored cells stated at the end
   memory in au20_zf's form (the cursors as two cell pairs, the five parked words at SB + 136 as one list, SB + 232).
   words5_10 is          's AU_A20_proof (        ) words5_20, word for word (that file is not placed). r2 ASAN+UBSAN pin
   82286177; symbol plus offset only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A10_walkP AU_A10_walkC1 AU_A10_walkC2 AU_A10_walkC3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require Import AU_A10_base.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(** three munches as one (the outside of the joined list lies outside each) *)
Lemma munch3_10 : forall W W1 W2 W3 (m m1 m2 m3 : mem), munch W1 m m1 -> munch W2 m1 m2 -> munch W3 m2 m3 ->
  (forall x, outside W x -> outside W1 x /\ outside W2 x /\ outside W3 x) -> munch W m m3.
Proof.
  intros W W1 W2 W3 m m1 m2 m3 H1 H2 H3 HW x Hx. destruct (HW _ Hx) as (O1 & O2 & O3).
  rewrite (H3 x O3), (H2 x O2). exact (H1 x O1).
Qed.

(** five words as one cell list (AU_A20_proof          words5_20, word for word) *)
Lemma words5_10 {rc : runConstT} : forall (m : word -> option byte) A (a b c d e : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A [C8 a] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (A + 8) [C8 b] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (A + 16) [C8 c] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (A + 24) [C8 d] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m (A + 32) [C8 e] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m A [C8 a; C8 b; C8 c; C8 d; C8 e].
Proof.
  intros m A a b c d e H0 H1 H2 H3 H4.
  apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m A [C8 a] _)).
  split; [exact H0|]. change (Z.of_nat (cells_size [C8 a])) with 8.
  apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m (A + 8) [C8 b] _)).
  split; [exact H1|]. change (Z.of_nat (cells_size [C8 b])) with 8. replace (A + 8 + 8) with (A + 16) by lia.
  apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m (A + 16) [C8 c] _)).
  split; [exact H2|]. change (Z.of_nat (cells_size [C8 c])) with 8. replace (A + 16 + 8) with (A + 24) by lia.
  apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m (A + 24) [C8 d] _)).
  split; [exact H3|]. change (Z.of_nat (cells_size [C8 d])) with 8. replace (A + 24 + 8) with (A + 32) by lia.
  exact H4.
Qed.

(** a shadow address of an 8-aligned run, granule k *)
Lemma shr3_add10 : forall p k, 0 <= p -> 0 <= k -> Z.shiftr (p + 8 * k) 3 = Z.shiftr p 3 + k.
Proof.
  intros p k P K. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  replace (p + 8 * k) with (p + k * 8) by lia. rewrite Z.div_add by lia. reflexivity.
Qed.

(**     speed: lia over a context without its disjunctions (each one doubles lia's work); a separation goal keeps only the
    disjunction(s) it needs, passed by name *)
Ltac nodj10 := repeat match goal with H : _ \/ _ |- _ => clear H end.
Ltac lz10 := nodj10; lia.
Ltac keep1 S := repeat match goal with H : _ \/ _ |- _ => assert_fails (constr_eq H S); clear H end.
Ltac keep2 S T :=
  repeat match goal with H : _ \/ _ |- _ => assert_fails (constr_eq H S); assert_fails (constr_eq H T); clear H end.
Ltac tr10 X MU WM S :=
  eapply rw_cells_transport; [exact X| exact MU| exact WM|
    cbn [cells_size csize Nat.add disjoint_from]; repeat split; keep1 S; lia].
Ltac tr10o X MU WM S T :=
  eapply rw_cells_transport; [exact X| exact MU| exact WM|
    cbn [cells_size csize Nat.add disjoint_from]; repeat split; keep2 S T; lia].
Ltac tr10b X MUa WMa MUb WMb S :=
  eapply rw_cells_transport; [| exact MUb| exact WMb| cbn [cells_size csize Nat.add disjoint_from]; repeat split; keep1 S; lia];
  tr10 X MUa WMa S.
Ltac rg10 R := eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact R| lz10| lz10].

Section Seg.
  Context {rc : runConstT}.
  Variables (F : bvmap 5 word) (fc : bv 32).

  Lemma au10_zf : forall (Q : machine_state -> Prop) (RNG : LibA.ExecF.footprint) (m : mem) (SB pv n lo hi b kf sho D DO : Z)
      (w0 w8 w24 w32 w136 w144 w152 w160 w168 w232 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x20 x21 x23 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= SB -> SB + 536 <= 2^64 -> 0 < pv -> pv + 112 <= 2^64 -> pv mod 8 = 0 ->
    0 <= D < 2^64 -> 0 <= DO < 2^64 -> 0 <= n < 2^64 -> 0 <= lo < 256 -> 0 <= hi < 256 -> 0 <= b < 256 -> 0 <= sho < 2^64 ->
    0 <= Z.shiftr pv 3 + sho -> Z.shiftr pv 3 + sho + 5 <= 2^64 ->
    (Z.shiftr pv 3 + sho + 5 <= pv \/ pv + 40 <= Z.shiftr pv 3 + sho) ->
    (Z.shiftr pv 3 + sho + 5 <= SB \/ SB + 536 <= Z.shiftr pv 3 + sho) ->
    (pv + 112 <= SB \/ SB + 536 <= pv) ->
    (pv + 112 <= AddrAU.d_sc_out \/ AddrAU.d_sc_out + 8 <= pv) -> (SB + 536 <= AddrAU.d_sc_out \/ AddrAU.d_sc_out + 8 <= SB) ->
    (Z.shiftr (P10_FLUSHES + 4 * (b mod 7)) 3 + sho + 1 <= pv \/ pv + 40 <= Z.shiftr (P10_FLUSHES + 4 * (b mod 7)) 3 + sho) ->
    (Z.shiftr (P10_FLUSHES + 4 * (b mod 7)) 3 + sho + 1 <= SB \/ SB + 536 <= Z.shiftr (P10_FLUSHES + 4 * (b mod 7)) 3 + sho) ->
    mem_inv psegs m ->
    rw_cells psegs m (SB + 392) [C8 (wz sho)] ->
    rw_cells psegs m (SB + 440) [C8 (wz P10_SCI_BASE)] -> rw_cells psegs m AddrAU.d_sc_in [C8 (wz D)] ->
    rw_cells psegs m (SB + 424) [C8 (wz P10_SCO_BASE)] -> rw_cells psegs m AddrAU.d_sc_out [C8 (wz DO)] ->
    rw_cells psegs m (SB + 136) [C8 w136; C8 w144; C8 w152; C8 w160; C8 w168] -> rw_cells psegs m (SB + 232) [C8 w232] ->
    rw_cells psegs m pv [C8 w0; C4 w8] -> rw_cells psegs m (pv + 24) [C8 w24; C4 w32] ->
    u8ro psegs m (Z.shiftr pv 3 + sho) z5 ->
    u8ro psegs m (Z.shiftr (P10_FLUSHES + 4 * (b mod 7)) 3 + sho) [Z_to_bv 8 kf] ->
    (kf = 0 \/ (1 <= kf <= 7 /\ (P10_FLUSHES + 4 * (b mod 7)) mod 8 + 3 < kf)) ->
    LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> LibA.ExecF.rng RNG SB 536 ->
    LibA.ExecF.rng RNG AddrAU.d_sc_in 8 -> LibA.ExecF.rng RNG AddrAU.d_sc_out 8 ->
    LibA.ExecF.rng RNG pv 40 -> LibA.ExecF.rng RNG (Z.shiftr pv 3 + sho) 5 ->
    LibA.ExecF.rng RNG (Z.shiftr (P10_FLUSHES + 4 * (b mod 7)) 3 + sho) 1 ->
    (forall m', munch [(pv, pv + 12); (pv + 24, pv + 36); (SB + 136, SB + 176); (SB + 232, SB + 240)] m m' ->
       wmono psegs m m' -> mem_inv psegs m' ->
       rw_cells psegs m' pv [C8 (wz D); C4 (wz n)] ->
       rw_cells psegs m' (pv + 24) [C8 (wz DO); C4 (wz ((lo + 256 * hi) mod 16385))] ->
       rw_cells psegs m' (SB + 136) [C8 (wz (Z.shiftr pv 3 + sho)); C8 (wz (pv + 24)); C8 (wz (pv + 8));
                                     C8 (wz (Z.shiftr (pv + 32) 3 + sho)); C8 (wz (Z.shiftr (pv + 8) 3 + sho))] ->
       rw_cells psegs m' (SB + 232) [C8 (wz (pv + 32))] ->
       forall (y12 y13 y14 : word),
       LibA.ExecF.evtF psegs RNG Q (MS (mkR (wz P10_RET_DEFLATE) x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz pv) (wz (b mod 7))
                                 y12 y13 y14 (wz (pv + 32)) x16 x17
                                 (wz pv) (wz ((lo + 256 * hi) mod 16385)) (wz (P10_FLUSHES + 4 * (b mod 7)))
                                 (wz (Z.shiftr (pv + 24) 3 + sho)) (wz n) x23 (wz hi) (wz (b mod 7)) x26
                                 x27 x28 x29 x30 x31)
                            F (wz AddrAU.f_deflate) fc None m' (seg_rom psegs))) ->
    LibA.ExecF.evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz SB) (wz b) x11 x12 x13 x14 x15 x16 x17
                              (wz pv) (wz lo) x20 x21 (wz n) x23 (wz hi) x25 x26 x27 x28 x29 x30 x31)
                         F (wz P10_RET_U8C) fc None m (seg_rom psegs)).
  Proof.
    intros until x31.
    intros SB0 SBB P0 PB P8 DR DOR NR LOR HIR BR SHOR SH0 SHB SEPS SEPF SEPP SEPO SEPOF SEPK SEPKF MI S392 S440 SCI S424 SCO
      SPK S232 C0 C24 USH UKF KF RIMG RSB RSI RSO RPV RSH RKF K.
    pose proof (Z.mod_pos_bound b 7 ltac:(lia)) as FLR.
    (* the cell lists, one cell at a time *)
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m (SB + 136) [C8 w136] _) SPK) as [C136 R1].
    change (Z.of_nat (cells_size [C8 w136])) with 8 in R1.
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m (SB + 136 + 8) [C8 w144] _) R1) as [C144 R2].
    change (Z.of_nat (cells_size [C8 w144])) with 8 in R2.
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m (SB + 136 + 8 + 8) [C8 w152] _) R2) as [C152 R3].
    change (Z.of_nat (cells_size [C8 w152])) with 8 in R3.
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m (SB + 136 + 8 + 8 + 8) [C8 w160] _) R3) as [C160 C168].
    change (Z.of_nat (cells_size [C8 w160])) with 8 in C168.
    replace (SB + 136 + 8) with (SB + 144) in C144 by lz10.
    replace (SB + 136 + 8 + 8) with (SB + 152) in C152 by lz10.
    replace (SB + 136 + 8 + 8 + 8) with (SB + 160) in C160 by lz10.
    replace (SB + 136 + 8 + 8 + 8 + 8) with (SB + 168) in C168 by lz10.
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m pv [C8 w0] _) C0) as [C0a C8a].
    change (Z.of_nat (cells_size [C8 w0])) with 8 in C8a.
    destruct (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m (pv + 24) [C8 w24] _) C24) as [C24a C32a].
    change (Z.of_nat (cells_size [C8 w24])) with 8 in C32a. replace (pv + 24 + 8) with (pv + 32) in C32a by lz10.
    (* ==== au10_c1: next_in := sc_in ; s1 + 168 := shadow(s + 8) ==== *)
    eapply (AU_A10_walkC1.au10_c1 F fc Q RNG m SB pv b D sho (Z.shiftr pv 3 + sho) w0 w168);
      [ lz10 | lz10 | lz10 | lz10 | exact P8 | lz10 | lz10 | lz10 | reflexivity | lz10 | lz10 | exact SEPS | exact SEPF | exact SEPP
      | exact MI | exact S392 | rg10 RSB | exact S440 | rg10 RSB | exact SCI | exact RSI | exact C0a | rg10 RPV
      | exact C168 | rg10 RSB | exact USH | exact RSH | ].
    intros m1 MU1 WM1 MI1 C0' C168' USH1.
    (* ==== au10_c2: avail_in := n ; next_out := sc_out ; the parked words ==== *)
    eapply (AU_A10_walkC2.au10_c2 F fc Q RNG m1 SB pv n DO sho (Z.shiftr pv 3 + sho) (wz b) (wz 0) w8 w24 w136 w144 w152 w160);
      [ lz10 | lz10 | lz10 | lz10 | exact P8 | lz10 | lz10 | lz10 | reflexivity | lz10 | lz10 | exact SEPS | exact SEPF | exact SEPP
      | exact SEPO | exact SEPOF | exact MI1
      | tr10 S424 MU1 WM1 SEPP | rg10 RSB | tr10o SCO MU1 WM1 SEPO SEPOF | exact RSO | tr10 C8a MU1 WM1 SEPP | rg10 RPV | tr10 C24a MU1 WM1 SEPP | rg10 RPV
      | tr10 C136 MU1 WM1 SEPP | rg10 RSB | tr10 C144 MU1 WM1 SEPP | rg10 RSB | tr10 C152 MU1 WM1 SEPP | rg10 RSB | tr10 C160 MU1 WM1 SEPP | rg10 RSB
      | exact USH1 | exact RSH | ].
    intros m2 MU2 WM2 MI2 C8' C24' C136' C144' C152' C160' USH2.
    (* ==== au10_c3a: avail_out := cap ; s1 + 232 := s + 32 ==== *)
    eapply (AU_A10_walkC3.au10_c3a F fc Q RNG m2 SB pv lo hi b sho w32 w232);
      [ lz10 | lz10 | lz10 | lz10 | exact P8 | lz10 | lz10 | lz10 | lz10 | exact SEPP | exact MI2
      | tr10b C32a MU1 WM1 MU2 WM2 SEPP | rg10 RPV | tr10b S232 MU1 WM1 MU2 WM2 SEPP | rg10 RSB | ].
    intros m3 y10 y11 y12 y13 y14 MU3 WM3 MI3 C32' C232'.
    (* ==== au10_c3b: the flushes entry's shadow byte ==== *)
    assert (S392c : rw_cells psegs m3 (SB + 392) [C8 (wz sho)]).
    { eapply rw_cells_transport; [| exact MU3| exact WM3| cbn [cells_size csize Nat.add disjoint_from]; repeat split; keep1 SEPP; lia].
      eapply rw_cells_transport; [| exact MU2| exact WM2| cbn [cells_size csize Nat.add disjoint_from]; repeat split; keep1 SEPP; lia].
      tr10 S392 MU1 WM1 SEPP. }
    assert (UKF3 : u8ro psegs m3 (Z.shiftr (P10_FLUSHES + 4 * (b mod 7)) 3 + sho) [Z_to_bv 8 kf]).
    { unfold u8ro in *.
      eapply ShadowKitA.bytes_at_munch; [| exact MU3| intros i Hi; cbn [length] in Hi; cbn [outside]; repeat split; clear - Hi SEPK SEPKF; lia].
      eapply ShadowKitA.bytes_at_munch; [| exact MU2| intros i Hi; cbn [length] in Hi; cbn [outside]; repeat split; clear - Hi SEPK SEPKF; lia].
      eapply ShadowKitA.bytes_at_munch; [exact UKF| exact MU1| intros i Hi; cbn [length] in Hi; cbn [outside]; repeat split; clear - Hi SEPK SEPKF; lia]. }
    eapply (AU_A10_walkC3.au10_c3b F fc Q RNG m3 SB (b mod 7) sho kf);
      [ lz10 | lz10 | lz10 | lz10 | exact MI3 | exact S392c | rg10 RSB | exact UKF3 | exact RKF | exact KF | ].
    intros y10' y11'.
    (* ==== au10_c4: s9 := flushes[fl] ; deflate(s, s9) ==== *)
    eapply (AU_A10_walkP.au10_c4 F fc Q RNG m3 pv (b mod 7)); [lz10 | exact MI3 | exact RIMG |].
    (* ==== the continuation: the joined munch and the stored cells at m3 ==== *)
    assert (E8 : Z.shiftr (pv + 8) 3 = Z.shiftr pv 3 + 1)
      by (clear - P0; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (E24 : Z.shiftr (pv + 24) 3 = Z.shiftr pv 3 + 3)
      by (clear - P0; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    assert (E32 : Z.shiftr (pv + 32) 3 = Z.shiftr pv 3 + 4)
      by (clear - P0; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    replace (Z.shiftr pv 3 + sho + 3) with (Z.shiftr (pv + 24) 3 + sho) by lz10.
    apply (K m3).
    - eapply (munch3_10 _ _ _ _ m m1 m2 m3 MU1 MU2 MU3).
      intros x Hx. cbn [outside] in Hx |- *. destruct Hx as (O1 & O2 & O3 & O4 & _). repeat split; clear - O1 O2 O3 O4; lia.
    - exact (wmono_trans psegs _ _ _ (wmono_trans psegs _ _ _ WM1 WM2) WM3).
    - exact MI3.
    - apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m3 pv [C8 (wz D)] _)).
      change (Z.of_nat (cells_size [C8 (wz D)])) with 8. split.
      + eapply rw_cells_transport; [| exact MU3| exact WM3| cbn [cells_size csize Nat.add disjoint_from]; repeat split; keep1 SEPP; lia].
        tr10 C0' MU2 WM2 SEPP.
      + tr10 C8' MU3 WM3 SEPP.
    - apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Startup_kit.rw_cells_app psegs m3 (pv + 24) [C8 (wz DO)] _)).
      change (Z.of_nat (cells_size [C8 (wz DO)])) with 8. replace (pv + 24 + 8) with (pv + 32) by lz10. split.
      + tr10 C24' MU3 WM3 SEPP.
      + exact C32'.
    - replace (Z.shiftr (pv + 32) 3 + sho) with (Z.shiftr pv 3 + sho + 4) by lz10.
      replace (Z.shiftr (pv + 8) 3 + sho) with (Z.shiftr pv 3 + sho + 1) by lz10.
      apply words5_10.
      + tr10 C136' MU3 WM3 SEPP.
      + replace (SB + 136 + 8) with (SB + 144) by lz10. tr10 C144' MU3 WM3 SEPP.
      + replace (SB + 136 + 16) with (SB + 152) by lz10. tr10 C152' MU3 WM3 SEPP.
      + replace (SB + 136 + 24) with (SB + 160) by lz10. tr10 C160' MU3 WM3 SEPP.
      + replace (SB + 136 + 32) with (SB + 168) by lz10. tr10b C168' MU2 WM2 MU3 WM3 SEPP.
    - exact C232'.
  Qed.
End Seg.
