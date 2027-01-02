(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Zlib_iface Zh_kit Z_ikit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Zf_isync_defs Zf_iresetG Zf_isync_srch Zf_isync_pro Zf_isync_drn Zf_isync_cmt.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Zg_isync_pureA.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState Inflate InflateSync.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** the search's count stays in 0 .. 4, and its index within the bytes *)
Lemma ssl_range : forall l got next, 0 <= got <= 4 -> 0 <= fst (syncsearch_loop l got next) <= 4.
Proof.
  induction l as [|b l IH]; intros got next H; [cbn [syncsearch_loop fst]; lia|].
  destruct (Z_lt_ge_dec got 4) as [L4|G4].
  - rewrite ssl_cons by lia. apply IH. pose proof (sync_step_range got b ltac:(lia)). lia.
  - rewrite ssl_full by lia. cbn [fst]. lia.
Qed.

Lemma ssl_next : forall l got next, next <= snd (syncsearch_loop l got next) <= next + Z.of_nat (length l).
Proof.
  induction l as [|b l IH]; intros got next; [cbn [syncsearch_loop snd length]; lia|].
  destruct (Z_lt_ge_dec got 4) as [L4|G4].
  - rewrite ssl_cons by lia. specialize (IH (sync_step got b) (next + 1)). cbn [length]. lia.
  - rewrite ssl_full by lia. cbn [snd length]. lia.
Qed.

(* [the search over the input from the state at E: (the new have, the bytes consumed)] *)
Definition isy_gl (s : inflate_state) (k : nat) (r : Z) (inb : list byte) : Z * Z :=
  syncsearch_loop (bz8 inb) (is_have (isy_sE s k r)) 0.

Lemma isy_gl_range : forall s k r inb,
  0 <= fst (isy_gl s k r inb) <= 4 /\ 0 <= snd (isy_gl s k r inb) <= Z.of_nat (length inb).
Proof.
  intros s k r inb. unfold isy_gl. split.
  - apply ssl_range. unfold isy_sE. ired. apply ssl_range. lia.
  - pose proof (ssl_next (bz8 inb) (is_have (isy_sE s k r)) 0) as H. rewrite bz8_length in H. lia.
Qed.

Lemma isy_sub_W1 : forall L lo sp, sub_fp [(lo, bv_unsigned sp)] (isy_W L lo sp).
Proof. intros L lo sp x H. unfold isy_W in H. cbn [outside] in *. intuition lia. Qed.
Lemma isy_sub_W2 : forall L lo sp, sub_fp [(lo, bv_unsigned sp); (il_As L, il_As L + 168)] (isy_W L lo sp).
Proof. intros L lo sp x H. unfold isy_W in H. cbn [outside] in *. intuition lia. Qed.

Lemma isy_walk : forall (L : ilay) (s : inflate_state) (lo : Z) (ni ain ti no ao to : Z) (p1 p2 : list byte)
    (wmsg wopq wdt : word) (p3 : list byte) (wad wrs : word) (k : nat) (r : Z) (inb : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 96 -> 0x5c000 <= lo ->
  rw_cells psegs m (il_S L) (irg_strm (il_As L) ni ain ti no ao to p1 p2 wmsg wopq wdt p3 wad wrs) ->
  isA m L s -> isT m L s ->
  HEAD <= is_mode s <= SYNC -> is_mode s <> SYNC ->
  is_bits s = 8 * Z.of_nat k + r -> 0 <= r < 8 -> (k <= 4)%nat -> 0 <= is_hold s < 2^64 ->
  is_wbits s = 15 -> is_flags s = 0 ->
  bytes_at psegs m ni inb -> Z.of_nat (length inb) = ain -> 0 <= ain < 2^31 -> 0 <= ni -> ni + ain < 2^63 ->
  0 <= ti -> ti + ain < 2^63 ->
  ni + ain <= lo -> (ni + ain <= il_As L \/ il_As L + 168 <= ni) ->
  bv_unsigned sp <= il_S L -> il_S L + 112 < 2^63 -> 0 < il_As L -> il_As L + 7176 <= lo ->
  mem_inv psegs m ->
  evt psegs (fun ms' => exists m',
      (ain = 0 /\ is_bits s < 8
       /\ isy_retm (-5) (isy_W L lo sp) lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m m' ms'
       /\ rw_cells psegs m' (il_S L) (irg_strm (il_As L) ni ain ti no ao to p1 p2 wmsg wopq wdt p3 wad wrs))
      \/ (~ (ain = 0 /\ is_bits s < 8) /\ fst (isy_gl s k r inb) <> 4
          /\ isy_retm (-3) (isy_W L lo sp) lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m m' ms'
          /\ rw_cells psegs m' (il_S L)
               (irg_strm (il_As L) (ni + snd (isy_gl s k r inb)) (ain - snd (isy_gl s k r inb)) (ti + snd (isy_gl s k r inb))
                  no ao to p1 p2 wmsg wopq wdt p3 wad wrs))
      \/ (~ (ain = 0 /\ is_bits s < 8) /\ fst (isy_gl s k r inb) = 4
          /\ isy_retm 0 (isy_W L lo sp) lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m m' ms'
          /\ rw_cells psegs m' (il_S L)
               (irg_strm (il_As L) (ni + snd (isy_gl s k r inb)) (ain - snd (isy_gl s k r inb)) (ti + snd (isy_gl s k r inb))
                  no ao to p1 p2 (wz 0) wopq (wz 0) p3 (wz 1) wrs)
          /\ isA m' L (isy_sF (isy_sE s k r)) /\ isT m' L (isy_sF (isy_sE s k r))))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (il_S L)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz ZF_ISY_ENTRY) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros STK LO1 LO2 ZS GA GT RM NS RB Rr Rk RH WB FL BY HL RA Rni Rni2 Rti Rti2 PIN PIN2 SPS S63 As0 As1 MI.
  destruct (isy_gl_range s k r inb) as [RG RLEN].
  assert (RBITS : 0 <= is_bits s < 64) by lia.
  (* S0 *)
  eapply evt_cut.
  { eapply (isy_pro L s lo ni ain ti no ao to p1 p2 wmsg wopq wdt p3 wad wrs);
      [exact STK | lia | exact LO2 | exact ZS | exact GA | exact RM | exact RBITS | exact RA | exact SPS | exact S63 | exact As0 | exact As1 | exact MI]. }
  intros ms1 [(E0 & EB & PO) | (NB & PO)].
  - (* Z_BUF_ERROR *)
    destruct PO as (m1 & PO). unfold isy_retm in PO.
    destruct PO as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & -> & A0 & MU1 & WM1 & MI1 & STK1).
    apply evt_done. exists m1. left. split; [exact E0|]. split; [exact EB|]. split.
    + unfold isy_retm. do 15 eexists. split; [reflexivity|]. split; [exact A0|].
      split; [exact (munch_weaken _ _ _ _ (isy_sub_W1 L lo sp) MU1)|]. split; [exact WM1|]. split; [exact MI1| exact STK1].
    + eapply (rw_cells_transport psegs _ m m1); [exact ZS | exact MU1 | exact WM1 |].
      cbn [disjoint_from]. split; [right; lia| exact I].
  - unfold isy_at_B in PO.
    destruct PO as (t0' & t1' & t2' & a1' & a3' & a4' & a6' & a7' & t3' & t4' & t5' & t6' & j0 & jb & m1 & -> & FR1 & STK1 & ZS1 & GA1 & MU1 & WM1 & MI1).
    assert (BY1 : bytes_at psegs m1 ni inb).
    { eapply (bytes_at_transport psegs _ m m1); [exact BY | exact MU1 |]. cbn [disjoint_from]. split; [left; lia| exact I]. }
    assert (GT1 : isT m1 L s).
    { eapply (isT_munch m m1 L s); [exact GT | exact MU1 | exact WM1 |]. cbn [disjoint_from]. split; [left; lia| exact I]. }
    (* S1 *)
    eapply evt_cut.
    { eapply (isy_drn L s lo ni ain ti no ao to p1 p2 wmsg wopq wdt p3 wad wrs k r j0 jb s5 s4 s3 s2 s1 s0 ra);
        [exact FR1 | exact STK1 | lia | exact LO2 | exact ZS1 | exact GA1 | exact RM | exact NS | exact RB | exact Rr | exact Rk | exact RH | exact RA
        | exact SPS | exact S63 | exact As0 | exact As1 | exact MI1]. }
    intros ms2 PO. unfold isy_at_E in PO.
    destruct PO as (t0'' & t1'' & t2'' & a2'' & a3'' & a4'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & j0' & jb' & m2 & -> & FR2 & STK2 & ZS2 & GA2 & MU2 & WM2 & MI2).
    assert (BY2 : bytes_at psegs m2 ni inb).
    { eapply (bytes_at_transport psegs _ m1 m2); [exact BY1 | exact MU2 |]. cbn [disjoint_from]. split; [left; lia|]. split; [lia| exact I]. }
    assert (GT2 : isT m2 L (isy_sE s k r)).
    { assert (G : isT m2 L s).
      { eapply (isT_munch m1 m2 L s); [exact GT1 | exact MU2 | exact WM2 |]. cbn [disjoint_from]. split; [left; lia|]. split; [right; lia| exact I]. }
      destruct G as (pad & G). exists pad. unfold isT_cells in *. unfold isy_sE. ired. exact G. }
    assert (MU12 : munch (isy_W L lo sp) m m2).
    { eapply munch_trans; [exact (munch_weaken _ _ _ _ (isy_sub_W1 L lo sp) MU1) | exact (munch_weaken _ _ _ _ (isy_sub_W2 L lo sp) MU2)]. }
    assert (WM12 : wmono psegs m m2) by (eapply wmono_trans; [exact WM1 | exact WM2]).
    (* S2 *)
    eapply evt_cut.
    { eapply (isy_in (il_S L) (il_As L) ni ain ti no ao to p1 p2 wmsg wopq wdt p3 wad wrs inb (is_have (isy_sE s k r)));
        [exact ZS2 | exact BY2 | exact HL | exact Rni | exact Rni2 | exact RA | | exact MI2].
      unfold isy_sE. ired. apply ssl_range. lia. }
    intros ms3 (t0''' & a4''' & a5''' & a6''' & a7''' & ->).
    fold (isy_gl s k r inb).
    (* S3, S5, S6 *)
    eapply evt_mono.
    { eapply (isy_cmt L (isy_sE s k r) lo ni ain ti no ao to p1 p2 wmsg wopq wdt p3 wad wrs
                (fst (isy_gl s k r inb)) (snd (isy_gl s k r inb)) j0' jb' s5 s4 s3 s2 s1 s0 ra);
        [exact FR2 | exact STK2 | exact LO1 | exact LO2 | exact ZS2 | exact GA2 | exact GT2
        | unfold isy_sE; ired; unfold HEAD, SYNC; lia | unfold isy_sE; ired; exact WB | unfold isy_sE; ired; exact FL
        | exact RG | lia | lia | exact Rni | exact Rni2 | exact Rti | exact Rti2
        | exact SPS | exact S63 | exact As0 | exact As1 | exact MI2]. }
    intros ms4 (m4 & [(NG & RET & ZS4) | (G4 & RET & ZS4 & GA4 & GT4)]).
    + unfold isy_retm in RET.
      destruct RET as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & -> & A0 & MU4 & WM4 & MI4 & STK4).
      exists m4. right. left. split; [exact NB|]. split; [exact NG|]. split; [|exact ZS4].
      unfold isy_retm. do 15 eexists. split; [reflexivity|]. split; [exact A0|].
      split; [eapply munch_trans; [exact MU12 | exact MU4]|]. split; [eapply wmono_trans; [exact WM12 | exact WM4]|].
      split; [exact MI4| exact STK4].
    + unfold isy_retm in RET.
      destruct RET as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & -> & A0 & MU4 & WM4 & MI4 & STK4).
      exists m4. right. right. split; [exact NB|]. split; [exact G4|]. split; [|split; [exact ZS4| split; [exact GA4| exact GT4]]].
      unfold isy_retm. do 15 eexists. split; [reflexivity|]. split; [exact A0|].
      split; [eapply munch_trans; [exact MU12 | exact MU4]|]. split; [eapply wmono_trans; [exact WM12 | exact WM4]|].
      split; [exact MI4| exact STK4].
Qed.
