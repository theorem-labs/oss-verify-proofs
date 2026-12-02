(* W5N (                  , N4: inflate at every window 8..15 and the header window 0): copy of                         md5                                 ; module paths of the copied set moved to W5N (                  ). N4's window edits are marked [N4]. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                         md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* W5N at 1.4 (pc-inflate           , round B inflate class,                      ): diff3 merge of live W5N (       's N4 edits) with             's 1.4 W5R port over their common W5R base. *)
(* w5-carry r2 (unit-d): P/Zg_inffast_loop.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_defs2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Z_infl_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Z_infl_pure2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_c_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_c_tab.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zg_infl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zg_inffast_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zg_inffast_exit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zg_inffast_copy.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Zg_inffast_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zg_inffast_win.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zg_inffast_dist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Zg_inffast_len.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZProg ZIface InflateState InflateArms Inflate InflateFast InffastModel InffastCtx InffastSafe InffastMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImage.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_defs.slia_W5N_P_Z_infl_defs. (* slia pin (        applier): winner W5N/P/Z_infl_defs.v *)
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section LOOP.
Variables (X : ictx) (s : inflate_state) (c : icall) (r : iregs) (sv : ffsave).
Local Notation xx := (ffx_of s c r).

Definition loop_post (me : mem) (res : ffs * option (Z * option Z)) : machine_state -> Prop :=
  fun ms' => let '(f', mm) := res in
    exists x1 x5 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 m',
      ms' = FFX X s c r f' x1 x5 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 m'
      /\ munch (ffWb X) me m' /\ wmono psegs me m' /\ mem_inv psegs m'
      /\ FFMg X s c sv (brk_s s mm) (brk_c c mm) f' m' /\ FINV X s c f' /\ exit_ok f' = true.

Lemma ff_loop : forall k n f (x1 x7 x21 x25 x26 x27 : word) m,
  ix_ok X -> ff_restored s c r -> ff_typed X s c r -> FINV X s c f -> FFM X s c sv f m ->
  n <= Z.of_nat k ->
  loop_ok xx s (arr_len (ic_input c)) (arr_len (ic_outbuf c)) (arr_len (is_window s)) n f = true ->
  evt psegs (loop_post m (ffL xx s n f)) (FFL X s c r f PC_FF_LOOP x1 x7 x21 x25 x26 x27 m).
Proof.
  intros k; induction k as [|k IH]; intros n f x1 x7 x21 x25 x26 x27 m XO HRS HT FI HM Hn LOK.
  { rewrite loop_ok_le0 in LOK by lia. discriminate LOK. }
  destruct (Z.le_gt_cases n 0) as [Hle|Hgt]; [rewrite loop_ok_le0 in LOK by lia; discriminate LOK|].
  rewrite loop_ok_step in LOK by lia. rewrite ffL_step by lia.
  destruct (trip_ok xx s (arr_len (ic_input c)) (arr_len (ic_outbuf c)) (arr_len (is_window s)) f) eqn:TOK; [|discriminate LOK].
  pose proof (FFM_split X s c sv f m HM) as [HS HC]. pose proof HT as HT'.
  destruct HT' as (Pin & Pout & Rn & Rh & Rnh & Rin31 & Rp & Rl & Rpl & Rout31 & Rout & Rbeg & Bin & Bout & Bwin & Rb & Rhold
               & Rlb & Rdb & CPL & CPD & Rws & Rwh & Rwn & Rsane & Wnone & Wz & Whas & Fwb).
  ffx_pose HRS HT. ix_open XO. pose proof HRS as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6).
  eapply evt_cut; [eapply (ff_head X s c r sv f x1 x7 x21 x25 x26 x27 m m XO HRS HT FI HS (munch_refl _ _) (wmono_refl _ _) HC TOK)|].
  intros ms' TP. destruct (fast_trip xx s f) as [f'|f' md g].
  -
    destruct TP as (y1 & y7 & y21 & y25 & y26 & y27 & m' & -> & MU & WM & MI' & HM' & FI').
    pose proof FI' as (Gb & Gh & Gin & Gout & Gob & Gbytes).
    unfold FFL, ff_sp, PC_FF_COND. zs. br_cases Kin.
    +
      replace (f_in f' <? x_last xx) with false in LOK |- * by (symmetry; apply Z.ltb_ge; lia). cbn [andb] in LOK |- *.
      apply evt_done. unfold loop_post. do 20 eexists. split; [eapply FFX_intro; reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [exact MI'|]. split; [exact HM'|]. split; [exact FI'| exact LOK].
    + replace (f_in f' <? x_last xx) with true in LOK |- * by (symmetry; apply Z.ltb_lt; lia). cbn [andb] in LOK |- *.
      zs. br_cases Kout.
      *
        replace (f_out f' <? x_end xx) with true in LOK |- * by (symmetry; apply Z.ltb_lt; lia).
        eapply evt_mono.
        -- eapply evt_eq; [| eapply (IH (n - 1) f' _ _ _ _ _ _ m'); first [eassumption | lia] ].
           eapply FFL_intro2; fnorm; ffreg.
        -- intros ms2 LP. unfold loop_post in LP |- *. destruct (ffL xx s (n - 1) f') as [f2 mm].
           destruct LP as (z1 & z5 & z7 & z8 & z9 & z18 & z19 & z20 & z21 & z22 & z23 & z24 & z25 & z26 & z27 & z28 & z29 & z30 & z31 & m2 & -> & MU2 & WM2 & MI2 & HM2 & FI2 & XOK).
           do 20 eexists. split; [reflexivity|].
           split; [eapply munch_trans; [exact MU| exact MU2]|]. split; [eapply wmono_trans; [exact WM| exact WM2]|].
           split; [exact MI2|]. split; [exact HM2|]. split; [exact FI2| exact XOK].
      *
        replace (f_out f' <? x_end xx) with false in LOK |- * by (symmetry; apply Z.ltb_ge; lia).
        zs.
        apply evt_done. unfold loop_post. do 20 eexists. split; [eapply FFX_intro; reflexivity|].
        split; [exact MU|]. split; [exact WM|]. split; [exact MI'|]. split; [exact HM'|]. split; [exact FI'| exact LOK].
  -
    destruct TP as (y1 & y5 & y7 & y8 & y9 & y18 & y19 & y20 & y21 & y22 & y23 & y24 & y25 & y26 & y27 & y28 & y29 & y30 & y31 & m' & -> & MU & WM & MI' & HM' & FI').
    apply evt_done. unfold loop_post. do 20 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI'|]. split; [exact HM'|]. split; [exact FI'| exact LOK].
Qed.
End LOOP.
