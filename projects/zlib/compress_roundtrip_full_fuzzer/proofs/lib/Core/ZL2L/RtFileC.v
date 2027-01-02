(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2L.RtFileC — open / read / close of zlib-98kb's round-trip harness (streaming-file mode) as RtM2FileDefs'
      callee contracts, at the instance environment RtEnvLX r2 (            ,           ;           s1 /        s3).
      NEW.  r1.

    The machine walks are unit-d's W5P/P/Drv_sys (        , pkg-clicap-ud-r2): musl's wrappers in the round-trip
    plain image, each an [impl] of its syscall node with the node's own decoder ([NOpen] / [dec_open],
    [NRead] / [dec_read], [NClose] / [dec_close]) - node for node and decoder for decoder RtMSpec's [s_open] /
    [s_read] / [s_close].  Their fd / count bounds are Lib/Nodes' [at_node] domain of NRead / NClose
    ([3 <= fd < 2^32], [0 < count <=           ]); RtM2FileDefs r2's contracts carry them (          s2).  read is
    ZL2L/RtSysW's [read_specW], Drv_sys's walk at that whole count range.

    The bridge is RtHeapC's: the wrapper's [impl] read back as [evt] at the node ([impl_enode_inv_r]), the model's
    [msys] at the same node ([implM_sysk]), and [rt_env] / [rt_frame] after the call from [rt_env_sys] (Zh_kit's
    [lx_env_munch_gen] with the errno cell, which every wrapper writes, allowed: [lx_env_sys]).

    open: the model's open is C's ([s_open_c]: the descriptor or -1, errno aside), as RtMSpec's s_open is after
                  's          (cure (a),           s2). *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Uapi.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.FP ubsan_halts.Lib.Frame ubsan_halts.Lib.Exec ubsan_halts.Lib.Ceiling ubsan_halts.Lib.SysStep
  ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes ubsan_halts.Lib.MonadX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocBlocks
  ubsan_halts.Malloc.Malloc_iface ubsan_halts.Malloc.CeilWin.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad
  ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.MallocP.RMallocRep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.MallocP.RMallocTree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.MallocP.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.MallocP.RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Stdio_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Drv_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5P.P.Drv_sys.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImage
  Core.ZL2W.RtM2Defs Core.ZL2W.RtM2FileDefs Core.ZL2W.RtEnvLX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtWrBytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2L.RtEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2L.RtSysW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2L.RtMemcmp.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation psegs := RtImage.rt_psegs.


(* ------------------------------------------------------------------------- *)
(* 1. A node's impl read back (GzInst/GzBrLib's impl_enode_inv, at psegs)    *)
(* ------------------------------------------------------------------------- *)

Lemma impl_enode_inv_r : forall {A} n (pl : resp -> option A) (Q : A -> machine_state -> Prop) ms,
  impl psegs (at_node psegs) (enode n pl) (epost Q) ms ->
  evt psegs (fun ms1 => at_node psegs n ms1 /\
                        forall rsp a, pl rsp = Some a -> evt psegs (Q a) (nret ms1 rsp)) ms.
Proof.
  intros A n pl Q ms H. cbn [impl enode] in H. eapply evt_mono; [exact H|]. intros ms1 [Hat Hk].
  split; [exact Hat|]. intros rsp a E. specialize (Hk rsp). rewrite E in Hk. exact Hk.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2. lx_env after a wrapper: Zh_kit's lx_env_munch_gen with the errno cell  *)
(* ------------------------------------------------------------------------- *)

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].

Section WithCeiling.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** The errno cell is in the statics range, but none of lx_env's static facts reads it. *)
Lemma lx_env_sys : forall W m m' s OW LB (sp tp : word) B lo errv errv' canary,
  RHEAP_frame_stmt ->
  lx_env m s OW LB sp tp B lo errv canary -> munch W m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  stk psegs m' lo (bv_unsigned sp) ->
  Forall (rclient_write_ok (OW ++ LB)) W ->
  (forall a, B <= a \/ ((symaddr (Symbols.Plain.Sec.s_init_array / 4096 * 4096)%Z)<= a < (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) /\ ~ (RERRNO <= a < RERRNO + 4)) -> outside W a) ->
  rw_cells psegs m' (errno_addr tp) [C4 errv'] ->
  lx_env m' s OW LB sp tp B lo errv' canary.
Proof.
  intros W m m' s OW LB sp tp B lo errv errv' canary HFRAME
    (HP & LXS & ZLS & SEW & SSP & AUX & SPB & B63 & ST & LOC & LOG & ERR & TP & MI) MU WM MI' ST' WOK OUT ERR'.
  pose proof (agree_on_of_munch _ _ _ MU WM) as AG.
  assert (IMG : forall a, (symaddr (Symbols.Plain.Sec.s_init_array / 4096 * 4096)%Z)<= a < (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) -> ~ (RERRNO <= a < RERRNO + 4) -> outside W a)
    by (intros a Ha He; apply OUT; right; auto).
  assert (SEW' : stderr_wfile0 m').
  { eapply stderr_wfile0_agree; [exact AG| | exact SEW].
    intros a Ha. apply IMG; unfold stderr_addr, RERRNO in *; lia. }
  unfold lx_env. split; [eapply HFRAME; eassumption|].
  split. { eapply lx_statics_agree; [exact AG| | exact LXS]. intros a Ha.
           apply IMG; unfold lxs_addr, stderr_addr, LX_GOT_STDERR, LX_STDERR_PTR, ZH_STATICS, RERRNO in *; lia. }
  split. { destruct ZLS as (N1 & N2 & MRP). unfold zl_statics.
           assert (TR : forall a : word, outside W (bv_unsigned a) -> m a = None -> m' a = None).
           { intros a Po E. pose proof (bv_unsigned_in_range 64 a) as Ra. change (bv_modulus 64) with (2^64) in Ra.
             destruct (AG (bv_unsigned a) Ra Po) as [E' _]. unfold wa in E'. rewrite Z_to_bv_bv_unsigned in E'. congruence. }
           split; [intros a Ha; apply TR; [apply IMG; unfold stderr_addr, ZL_RELRO_LO, ZL_RELRO_HI, ZH_STATICS, RERRNO in *; lia| apply N1; exact Ha]|].
           split; [intros a Ha; apply TR; [apply IMG; unfold stderr_addr, ZL_GOT_LO, ZL_GOT_HI, ZH_STATICS, RERRNO in *; lia| apply N2; exact Ha]|].
           eapply rw_cells_agree; [exact AG| exact MRP|]. intros a Ha. cbn in Ha.
           apply IMG; unfold stderr_addr, ZL_MREPL, ZH_STATICS, RERRNO in *; lia. }
  split; [exact SEW'|].
  split. { eapply ssp_cells_agree; [exact AG| | exact SSP]. intros a Ha.
           apply IMG; unfold ssp_addr, stderr_addr, got_ssp, ssp_guard, ZH_STATICS, RERRNO in *; lia. }
  split. { eapply rauxv_ok_agree; [exact AG| | | exact AUX]; intros a Ha;
           [apply OUT; left; exact Ha| apply IMG; unfold RAUXV_CELL, stderr_addr, ZH_STATICS, RERRNO in *; lia]. }
  split; [exact SPB|]. split; [exact B63|]. split; [exact ST'|]. split; [exact LOC|]. split; [exact LOG|].
  split; [exact ERR'|]. split; [exact TP| exact MI'].
Qed.

(* ------------------------------------------------------------------------- *)
(* 3. rt_env and rt_frame after a wrapper                                     *)
(* ------------------------------------------------------------------------- *)

(** What a wrapper may write: its frame (between [lo] and [sp]), the errno cell, or inside an owned block. *)
Definition sys_ok (lo sp : Z) (O : list (rgptr * Z)) (iv : Z * Z) : Prop :=
  (lo <= fst iv /\ snd iv <= sp) \/ iv = (RERRNO, RERRNO + 4)
  \/ (exists p k, In (p, k) O /\ raddr p <= fst iv /\ snd iv <= raddr p + k).

Lemma rt_env_sys : forall c s m m' (O : list (rgptr * Z)) (sp tp : word) lo errv' W,
  rt_env c s m O sp tp lo ->
  munch W m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo (bv_unsigned sp) ->
  rw_cells psegs m' (errno_addr tp) [C4 errv'] ->
  Forall (sys_ok lo (bv_unsigned sp) O) W ->
  rt_env c s m' O sp tp lo /\ rt_frame c s s m m' sp [].
Proof.
  intros c s m m' O sp tp lo errv' W [(errv & ENV) LOSP] MU WM MI' ST' ERR' WOK.
  pose proof ENV as (HP & LXS & ZLS & SEW & SSP & AUX & SPB & B63 & ST & LOC & LOG & ERR & TP & MI).
  assert (E1 : rt_env1 c s m O sp tp lo) by (exists errv; exact ENV).
  assert (GT : (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo) by (unfold GLOBALS_TOP in LOG; lia).
  (* an owned block, as the heap holds it *)
  assert (BLK : forall p k, In (p, k) O ->
            0 < raddr p /\ raddr p + k <= lo /\ (raddr p + k <= 0x10000 \/ (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= raddr p)).
  { intros p k Hin.
    destruct (rt_block c s m O sp tp lo (rblk (p, k)) E1 ltac:(apply in_or_app; left; apply in_map; exact Hin))
      as (H1 & H2 & H3 & H4).
    destruct p as [bp A]. unfold rblk, blk_addr, blk_size, raddr in *. cbn in *. lia. }
  (* every written interval misses the bytes the env and the caller read *)
  assert (MISS : forall iv, In iv W -> forall a,
            (bv_unsigned sp <= a \/ ((symaddr (Symbols.Plain.Sec.s_init_array / 4096 * 4096)%Z)<= a < (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) /\ ~ (RERRNO <= a < RERRNO + 4))
             \/ in_block (rc_lb c) a) ->
            ~ (fst iv <= a < snd iv)).
  { intros iv Hiv a Ha Hin. rewrite Forall_forall in WOK. destruct (WOK iv Hiv) as [Hs|[He|(p & k & Hpk & L & R)]].
    - destruct Ha as [Ha|[Ha|(b & Hb & Hab)]]; [lia| lia|].
      destruct (rt_block c s m O sp tp lo b E1 ltac:(apply in_or_app; right; exact Hb)) as (_ & _ & K & _).
      lia.
    - subst iv. cbn [fst snd] in Hin. destruct Ha as [Ha|[Ha|(b & Hb & Hab)]].
      + unfold RERRNO in Hin. lia.
      + lia.
      + destruct (rt_block c s m O sp tp lo b E1 ltac:(apply in_or_app; right; exact Hb)) as (_ & _ & _ & K).
        unfold RERRNO in Hin. lia.
    - destruct (BLK p k Hpk) as (B0 & B1 & B2). destruct Ha as [Ha|[Ha|(b & Hb & Hab)]].
      + lia.
      + lia.
      + destruct (rt_sep c s m O sp tp lo (rblk (p, k)) b E1 ltac:(apply in_map; exact Hpk) Hb) as [K|K];
          destruct p as [bp A]; unfold rblk, blk_addr, blk_size, raddr in *; cbn in *; lia. }
  assert (OUTW : forall a, rc_b c <= a \/ ((symaddr (Symbols.Plain.Sec.s_init_array / 4096 * 4096)%Z)<= a < (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) /\ ~ (RERRNO <= a < RERRNO + 4)) -> outside W a).
  { intros a Ha. apply outside_of_forall_r. intros iv Hiv. apply (MISS iv Hiv a).
    destruct Ha as [Ha|Ha]; [left; lia| right; left; exact Ha]. }
  split.
  - split; [| exact LOSP]. exists errv'.
    eapply lx_env_sys; [exact RHEAP_frame_proof| exact ENV| exact MU| exact WM| exact MI'| exact ST'| | exact OUTW| exact ERR'].
    rewrite Forall_forall in WOK |- *. intros iv Hiv. destruct (WOK iv Hiv) as [Hs|[He|(p & k & Hpk & L & R)]].
    + left. lia.
    + subst iv. right; left. cbn [fst snd].
      (* RLIBC / RGOT_SSP parse as Layout's numerals here; the goal holds RMallocRep's constants *)
      unfold RERRNO, RMallocRep.RCTX, RMallocRep.RSSP_GUARD, RMallocRep.RLIBC, RMallocRep.RGOT_SSP. lia.
    + right; right. exists (rblk (p, k)). split; [apply in_or_app; left; apply in_map; exact Hpk|].
      destruct p as [bp A]. unfold rblk, blk_addr, blk_size, raddr in *. cbn in *. lia.
  - unfold rt_frame. split; [| split; reflexivity].
    eapply lx_pres_of_munch; [exact MU| exact WM|]. intros a (_ & Hc).
    apply outside_of_forall_r. intros iv Hiv. apply (MISS iv Hiv a).
    destruct Hc as [Hc|[Hc|(Hs & Hns)]]; [left; exact Hc| right; right; exact Hc|].
    right; left. split; [exact Hs|]. intros He. apply Hns. unfold ralloc_static. right; left. exact He.
Qed.

(** The same with one more written range [(A, A + n)]: caller memory the callee is given (getcwd's buffer, in the
    caller's frame or in one of the client's blocks); the frame names it. *)
Lemma rt_env_sys_x : forall c s m m' (O : list (rgptr * Z)) (sp tp : word) lo errv' W A n,
  rt_env c s m O sp tp lo ->
  munch W m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo (bv_unsigned sp) ->
  rw_cells psegs m' (errno_addr tp) [C4 errv'] ->
  Forall (fun iv => sys_ok lo (bv_unsigned sp) O iv \/ iv = (A, A + n)) W ->
  rt_client c s sp A n -> 0 < n ->
  rt_env c s m' O sp tp lo /\ rt_frame c s s m m' sp [(A, A + n)].
Proof.
  intros c s m m' O sp tp lo errv' W A n [(errv & ENV) LOSP] MU WM MI' ST' ERR' WOK CL Hn.
  pose proof ENV as (HP & LXS & ZLS & SEW & SSP & AUX & SPB & B63 & ST & LOC & LOG & ERR & TP & MI).
  assert (E1 : rt_env1 c s m O sp tp lo) by (exists errv; exact ENV).
  assert (GT : (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo) by (unfold GLOBALS_TOP in LOG; lia).
  assert (BLK : forall p k, In (p, k) O ->
            0 < raddr p /\ raddr p + k <= lo /\ (raddr p + k <= 0x10000 \/ (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= raddr p)).
  { intros p k Hin.
    destruct (rt_block c s m O sp tp lo (rblk (p, k)) E1 ltac:(apply in_or_app; left; apply in_map; exact Hin))
      as (H1 & H2 & H3 & H4).
    destruct p as [bp A0]. unfold rblk, blk_addr, blk_size, raddr in *. cbn in *. lia. }
  assert (CLB : forall b, In b (rc_lb c) ->
            blk_addr b + blk_size b <= lo /\ (blk_addr b + blk_size b <= 0x10000 \/ (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= blk_addr b)).
  { intros b Hb. destruct (rt_block c s m O sp tp lo b E1 ltac:(apply in_or_app; right; exact Hb))
      as (_ & _ & K1 & K2). split; [exact K1| exact K2]. }
  assert (CLR : (bv_unsigned sp <= A /\ A + n <= rc_b c)
                \/ (exists b, In b (rc_lb c) /\ blk_addr b <= A /\ A + n <= blk_addr b + blk_size b)).
  { destruct CL as [H|[H|(H & _)]]; [left; exact H| right; exact H| lia]. }
  (* a wrapper's own writes miss the bytes the env and the caller read *)
  assert (MISS : forall iv, sys_ok lo (bv_unsigned sp) O iv -> forall a,
            (bv_unsigned sp <= a \/ ((symaddr (Symbols.Plain.Sec.s_init_array / 4096 * 4096)%Z)<= a < (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) /\ ~ (RERRNO <= a < RERRNO + 4))
             \/ in_block (rc_lb c) a) ->
            ~ (fst iv <= a < snd iv)).
  { intros iv Hok a Ha Hin. destruct Hok as [Hs|[He|(p & k & Hpk & L & R)]].
    - destruct Ha as [Ha|[Ha|(b & Hb & Hab)]]; [lia| lia|].
      destruct (rt_block c s m O sp tp lo b E1 ltac:(apply in_or_app; right; exact Hb)) as (_ & _ & K & _).
      lia.
    - subst iv. cbn [fst snd] in Hin. destruct Ha as [Ha|[Ha|(b & Hb & Hab)]].
      + unfold RERRNO in Hin. lia.
      + lia.
      + destruct (rt_block c s m O sp tp lo b E1 ltac:(apply in_or_app; right; exact Hb)) as (_ & _ & _ & K).
        unfold RERRNO in Hin. lia.
    - destruct (BLK p k Hpk) as (B0 & B1 & B2). destruct Ha as [Ha|[Ha|(b & Hb & Hab)]].
      + lia.
      + lia.
      + destruct (rt_sep c s m O sp tp lo (rblk (p, k)) b E1 ltac:(apply in_map; exact Hpk) Hb) as [K|K];
          destruct p as [bp A0]; unfold rblk, blk_addr, blk_size, raddr in *; cbn in *; lia. }
  (* the given range misses the stack base's bytes and the statics *)
  assert (MISSA : forall a, rc_b c <= a \/ ((symaddr (Symbols.Plain.Sec.s_init_array / 4096 * 4096)%Z)<= a < (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) /\ ~ (RERRNO <= a < RERRNO + 4)) ->
            ~ (A <= a < A + n)).
  { intros a Ha Hin. destruct CLR as [(C1 & C2)|(b & Hb & C1 & C2)].
    - destruct Ha as [Ha|(Ha & _)]; lia.
    - destruct (CLB b Hb) as (K1 & K2). destruct Ha as [Ha|(Ha & _)]; lia. }
  assert (OUTW : forall a, rc_b c <= a \/ ((symaddr (Symbols.Plain.Sec.s_init_array / 4096 * 4096)%Z)<= a < (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) /\ ~ (RERRNO <= a < RERRNO + 4)) -> outside W a).
  { intros a Ha. apply outside_of_forall_r. intros iv Hiv. rewrite Forall_forall in WOK.
    destruct (WOK iv Hiv) as [Hok| ->].
    - apply (MISS iv Hok a). destruct Ha as [Ha|Ha]; [left; lia| right; left; exact Ha].
    - cbn [fst snd]. exact (MISSA a Ha). }
  split.
  - split; [| exact LOSP]. exists errv'.
    eapply lx_env_sys; [exact RHEAP_frame_proof| exact ENV| exact MU| exact WM| exact MI'| exact ST'| | exact OUTW| exact ERR'].
    rewrite Forall_forall in WOK |- *. intros iv Hiv. destruct (WOK iv Hiv) as [[Hs|[He|(p & k & Hpk & L & R)]]| ->].
    + left. lia.
    + subst iv. right; left. cbn [fst snd].
      unfold RERRNO, RMallocRep.RCTX, RMallocRep.RSSP_GUARD, RMallocRep.RLIBC, RMallocRep.RGOT_SSP. lia.
    + right; right. exists (rblk (p, k)). split; [apply in_or_app; left; apply in_map; exact Hpk|].
      destruct p as [bp A0]. unfold rblk, blk_addr, blk_size, raddr in *. cbn in *. lia.
    + cbn [fst snd]. destruct CLR as [(C1 & C2)|(b & Hb & C1 & C2)].
      * left. cbn [fst snd]. lia.
      * right; right. exists b. split; [apply in_or_app; right; exact Hb| cbn [fst snd]; split; assumption].
  - unfold rt_frame. split; [| split; reflexivity].
    eapply lx_pres_of_munch; [exact MU| exact WM|]. intros a (HX & Hc).
    apply outside_of_forall_r. intros iv Hiv. rewrite Forall_forall in WOK.
    destruct (WOK iv Hiv) as [Hok| ->].
    + apply (MISS iv Hok a).
      destruct Hc as [Hc|[Hc|(Hs & Hns)]]; [left; exact Hc| right; right; exact Hc|].
      right; left. split; [exact Hs|]. intros He. apply Hns. unfold ralloc_static. right; left. exact He.
    + cbn [fst snd]. apply (proj2 (outside_rin [(A, A + n)] a)) in HX.
      cbn [outside] in HX. destruct HX as [HX _]. exact HX.
Qed.

(** A wrapper's writes miss the owned blocks: the caller's allocations are kept. *)
Lemma keeps_of_munch_r : forall W K (m m' : mem), munch W m m' -> wmono psegs m m' ->
  (forall a, 0 <= a < 2 ^ 64 -> ~ outside K a -> outside W a) -> keeps psegs K m m'.
Proof.
  intros W K m m' MU WM H x Hx. pose proof (agree_on_of_munch _ _ _ MU WM) as AG.
  pose proof (bv_unsigned_in_range 64 x) as R. change (bv_modulus 64) with (2 ^ 64) in R.
  destruct (AG (bv_unsigned x) R (H _ R Hx)) as [E W'].
  unfold wa in E, W'. rewrite Z_to_bv_bv_unsigned in E, W'. split; [exact E| exact W'].
Qed.

(** One entry of a duplicate-free id list differs from every other entry. *)
Lemma nodup_mid_map2 : forall {A B C} (f : A -> B) (g : B -> C) (l1 l2 : list A) (l3 : list B) x y,
  List.NoDup (map g (map f (l1 ++ x :: l2) ++ l3)) -> In y (l1 ++ l2) -> g (f x) <> g (f y).
Proof.
  intros A B C f g l1 l2 l3 x y ND Hy E.
  rewrite !map_app in ND. cbn [map] in ND. rewrite <- app_assoc in ND. cbn [app] in ND.
  apply NoDup_remove_2 in ND. apply ND. rewrite E.
  apply in_app_or in Hy as [Hy|Hy].
  - apply in_or_app. left. apply in_map. apply in_map. exact Hy.
  - apply in_or_app. right. apply in_or_app. left. apply in_map. apply in_map. exact Hy.
Qed.

(** Bytes read back as values and written again are the same bytes. *)
Lemma zbytes_unsigned_r : forall bs : list byte, zbytes (map bv_unsigned bs) = bs.
Proof.
  intros bs. unfold zbytes. rewrite map_map. rewrite <- (map_id bs) at 2. apply map_ext. intros b. cbv beta.
  apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range.
Qed.

(** The owned block a callee writes and every other owned block are apart. *)
Lemma rt_own_apart : forall c s m (O1 O2 : list (rgptr * Z)) (x y : rgptr * Z) (sp tp : word) lo,
  rt_env1 c s m (O1 ++ x :: O2) sp tp lo -> In y (O1 ++ O2) ->
  raddr (fst x) + snd x <= raddr (fst y) \/ raddr (fst y) + snd y <= raddr (fst x).
Proof.
  intros c s m O1 O2 x y sp tp lo (errv & HP & _) Hy.
  pose proof (RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
  pose proof (nodup_mid_map2 rblk blk_id O1 O2 (rc_lb c) x y ND Hy) as NE.
  assert (I1 : In (rblk x) (map rblk (O1 ++ x :: O2) ++ rc_lb c)).
  { apply in_or_app. left. apply in_map. apply in_or_app. right. left. reflexivity. }
  assert (I2 : In (rblk y) (map rblk (O1 ++ x :: O2) ++ rc_lb c)).
  { apply in_or_app. left. apply in_map. apply in_app_or in Hy as [Hy|Hy]; apply in_or_app;
      [left; exact Hy| right; right; exact Hy]. }
  destruct (RHEAP_blocks_disjoint_proof _ _ _ _ _ HP I1 I2 NE) as [D|D]; clear - D;
    destruct x as [[xb xa] xn], y as [[yb ya] yn]; unfold rblk, blk_addr, blk_size, raddr in *; cbn in *; lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* 4. The callee contracts at RtEnvLX                                        *)
(* ------------------------------------------------------------------------- *)

(** The model's three effects as C's functions: RtMSpec r1's s_open / s_read / s_close (gaddr = raddr). *)
Definition s_open_c (name : list Z) : M PState Z :=
  Monad.mbind (Monad.msys (NOpen (map (Z_to_bv 8) name)) dec_open)
    (fun a => Monad.mret (match a with SVal v => v | SErr _ => -1 end)).

Variable e : rt_eff (@M PState) rgptr.
Hypothesis E_OPEN : forall name, e_open e name = s_open_c name.
Variable fstk : rt_fcallee -> Z.
Hypothesis FSTK_OPEN : 112 <= fstk RFOpen.

Theorem rt_open_ok : rt_open_spec e raddr rt_env rt_frame fstk.
Proof.
  unfold rt_open_spec, call_contract.
  intros O p k name Hin Hlen ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
    t5 t6 F fc m c s lo Henv (-> & -> & (CB & CR) & PA & PK) Hlo Hsp Hfc.
  pose proof Henv as [(errv & ENV) LOSP].
  pose proof ENV as (HP & LXS & ZLS & SEW & (GOT & GUARD) & AUX & SPB & B63 & ST & LOC & LOG & ERR & TP & MI).
  assert (E1 : rt_env1 c s m O sp tp lo) by (exists errv; exact ENV).
  destruct (rt_block c s m O sp tp lo (rblk (p, k)) E1 ltac:(apply in_or_app; left; apply in_map; exact Hin))
    as (BA & BS & BLO & BIMG).
  (* the path is a heap block, so it ends at or below the heap ceiling, which is below 0x800000000000
     (Lib/Ceiling.alloc_ceiling_le): open's name lies below the task size *)
  assert (CEIL : raddr p + k <= alloc_ceiling).
  { assert (HinB : In (rblk (p, k)) (map rblk O ++ rc_lb c)) by (apply in_or_app; left; apply in_map; exact Hin).
    destruct (RHEAP_block_range_proof _ _ _ _ HP HinB) as (_ & _ & _ & H4 & _).
    destruct p as [bp A]. unfold rblk, blk_addr, blk_size in H4. cbn [fst snd] in H4. exact H4. }
  destruct p as [bp A]. unfold rblk, blk_addr, blk_size in BA, BS, BLO, BIMG. cbn [fst snd] in BA, BS, BLO, BIMG.
  unfold raddr in *. cbn [snd] in *.
  assert (TPv : bv_unsigned tp = RATP) by (rewrite TP; apply unsigned_lit; unfold RATP; lia).
  assert (GT : (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo) by (unfold GLOBALS_TOP in LOG; lia).
  unfold rlen in Hlen.
  set (path := map (Z_to_bv 8) name).
  assert (LP : Z.of_nat (length path) = Z.of_nat (length name)) by (unfold path; rewrite length_map; reflexivity).
  assert (PB : bytes_at psegs m (bv_unsigned (wz A)) (path ++ [Z_to_bv 8 0])).
  { rewrite unsigned_lit by lia. unfold path. unfold gz_bytes in CB. rewrite map_app in CB. exact CB. }
  assert (NZ : ~ In (Z_to_bv 8 0) path).
  { unfold path. intros Hin0. apply in_map_iff in Hin0 as (x & Ex & Hx). rewrite Forall_forall in CR.
    pose proof (CR x Hx) as Rx. apply (f_equal bv_unsigned) in Ex.
    rewrite !Z_to_bv_small in Ex by (change (bv_modulus 8) with 256; lia). lia. }
  rewrite E_OPEN. unfold s_open_c.
  apply implM_sysk.
  pose proof (P.Drv_sys.open_spec_v6 ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz RT_O_FLAGS) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
    s7 s8 s9
                s10 s11 t3 t4 t5 t6 F fc m path errv (rc_canary c) lo ST PB ERR GOT GUARD MI eq_refl NZ
                ltac:(lia)
                ltac:(rewrite TPv; unfold RATP; lia)
                ltac:(rewrite unsigned_lit by lia; left; lia)
                ltac:(rewrite unsigned_lit, TPv by lia; unfold RATP in *; lia)
                ltac:(unfold P.Drv_sys.ssp_guard; lia)
                ltac:(rewrite TPv; unfold P.Drv_sys.ssp_guard, RATP; lia)
                ltac:(rewrite TPv; unfold P.Drv_sys.got_ssp, RATP; lia)
                ltac:(rewrite TPv; unfold RATP; lia)
                ltac:(rewrite unsigned_lit by lia; ceil_bounds; lia)) as OP.
  apply impl_enode_inv_r in OP. eapply evt_mono; [exact OP|]. intros ms1 [Hat Hk]. split; [exact Hat|].
  intros rsp a Hdec. apply implM_ret. eapply evt_mono; [exact (Hk rsp a Hdec)|]. intros ms' POST.
  destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> &
                    MU & WM & MI' & ST' & ERR' & _ & _ & _ & RNG).
  destruct (rt_env_sys c s m m' O sp tp lo (P.Drv_sys.open_errno a errv)
              [(bv_unsigned sp - 112, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]
              Henv MU WM MI' ST' ERR') as [Henv' Hfr].
  { apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]; unfold sys_ok; cbn [fst snd].
    - left. lia.
    - right; left. rewrite TPv. unfold RERRNO, RATP. f_equal; lia. }
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|]. split; [exact Henv'|].
  split; [exact Hfr|].
  split.
  { eapply keeps_of_munch_r; [exact MU| exact WM|]. intros x Rx Kx. apply outside_of_forall_r.
    intros iv Hiv Hx. apply Kx. clear Kx. unfold fp_of. apply outside_of_forall_r.
    intros jv Hjv Hy. apply in_map_iff in Hjv as ([[bq Aq] nq] & <- & Hq). cbn [fst snd] in Hy.
    destruct (rt_block c s m O sp tp lo (rblk ((bq, Aq), nq)) E1 ltac:(apply in_or_app; left; apply in_map; exact Hq))
      as (_ & _ & QLO & QIMG).
    unfold rblk, blk_addr, blk_size in QLO, QIMG. cbn [fst snd] in QLO, QIMG.
    destruct Hiv as [<-|[<-|[]]]; cbn [fst snd] in Hx; rewrite ?TPv in Hx; unfold RATP in Hx; lia. }
  destruct a as [e0|v]; cbn [P.Drv_sys.open_ret].
  - split; [reflexivity| right; reflexivity].
  - split; [reflexivity| left; exact RNG].
Qed.

Definition s_read_c (fd : Z) (buf : rgptr) (want : Z) : M PState (option (list Z)) :=
  Monad.mbind (Monad.msys (NRead fd (raddr buf) want) (dec_read (raddr buf) want))
    (fun a => Monad.mret (match a with RdData bs => Some (map bv_unsigned bs) | RdErr _ => None end)).

Definition s_close_c (fd : Z) : M PState unit :=
  Monad.mbind (Monad.msys (NClose fd) dec_close) (fun _ => Monad.mret tt).

Hypothesis E_READ : forall fd b want, e_read e fd b want = s_read_c fd b want.
Hypothesis E_CLOSE : forall fd, e_close e fd = s_close_c fd.
Hypothesis FSTK_READ : 16 <= fstk RFRead.
Hypothesis FSTK_CLOSE : 32 <= fstk RFClose.

Theorem rt_read_ok : rt_read_spec e raddr rt_env rt_frame fstk.
Proof.
  unfold rt_read_spec, call_contract.
  intros O1 O2 b k fd want Hwk ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
    t5 t6 F fc m c s lo Henv (-> & -> & -> & (FD & WMAX) & PA & PK & WR) Hlo Hsp Hfc.
  pose proof Henv as [(errv & ENV) LOSP].
  pose proof ENV as (HP & LXS & ZLS & SEW & SSP & AUX & SPB & B63 & ST & LOC & LOG & ERR & TP & MI).
  assert (E1 : rt_env1 c s m (O1 ++ (b, k) :: O2) sp tp lo) by (exists errv; exact ENV).
  assert (INb : In (b, k) (O1 ++ (b, k) :: O2)) by (apply in_or_app; right; left; reflexivity).
  destruct (rt_block c s m (O1 ++ (b, k) :: O2) sp tp lo (rblk (b, k)) E1
              ltac:(apply in_or_app; left; apply in_map; exact INb))
    as (BA & BS & BLO & BIMG).
  destruct b as [bp A]. unfold rblk, blk_addr, blk_size in BA, BS, BLO, BIMG. cbn [fst snd] in BA, BS, BLO, BIMG.
  unfold raddr in *. cbn [snd] in *.
  assert (TPv : bv_unsigned tp = RATP) by (rewrite TP; apply unsigned_lit; unfold RATP; lia).
  assert (GT : (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo) by (unfold GLOBALS_TOP in LOG; lia).
  assert (UA : bv_unsigned (wz A) = A) by (apply unsigned_lit; lia).
  (* the room's present bytes, from its writability *)
  assert (WRw : wr_at psegs m A want).
  { destruct WR as (W0 & W1 & W2). split; [lia|]. split; [lia|]. intros i Hi. apply W2. lia. }
  destruct (RtWrBytes.wr_at_bytes m A want ltac:(lia) WRw) as (junk & Ljunk & Bjunk).
  assert (RWC : rw_cells psegs m (bv_unsigned (wz A)) [CB (Z.to_nat want) junk]).
  { rewrite UA. assert (Lj : length junk = Z.to_nat want) by lia. rewrite <- Lj.
    apply rw_cells_of_u8arr. split; [exact Bjunk| rewrite Ljunk; exact WRw]. }
  rewrite E_READ. unfold s_read_c, raddr. cbn [snd].
  apply implM_sysk.
  pose proof (RtSysW.read_specW ra sp gp tp t0 t1 t2 s0 s1 (wz fd) (wz A) (wz want) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                s8 s9 s10 s11 t3 t4 t5 t6 F fc m fd want junk errv lo ST RWC ERR MI eq_refl eq_refl
                ltac:(lia)
                ltac:(lia)
                ltac:(rewrite UA; lia)
                ltac:(lia)
                ltac:(rewrite TPv; unfold RATP; lia)
                ltac:(rewrite UA; lia)
                ltac:(rewrite UA, TPv; unfold RATP; lia)
                ltac:(rewrite TPv; unfold RATP; lia)) as RD.
  rewrite UA in RD.
  apply impl_enode_inv_r in RD. eapply evt_mono; [exact RD|]. intros ms1 [Hat Hk]. split; [exact Hat|].
  intros rsp a Hdec. apply implM_ret. eapply evt_mono; [exact (Hk rsp a Hdec)|]. intros ms' POST.
  destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> &
                    MU & WM & MI' & ST' & AR).
  assert (ERR' : exists ev, rw_cells psegs m' (errno_addr tp) [C4 ev]).
  { destruct a as [e0|bs]; destruct AR as (_ & H & _); eexists; exact H. }
  destruct ERR' as (ev & ERR').
  destruct (rt_env_sys c s m m' (O1 ++ ((bp, A), k) :: O2) sp tp lo ev _ Henv MU WM MI' ST' ERR') as [Henv' Hfr].
  { apply Forall_cons; [| apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]]; unfold sys_ok;
      cbn [fst snd].
    - left. lia.
    - right; right. exists (bp, A), k. split; [exact INb|]. unfold raddr; cbn [snd]. lia.
    - right; left. rewrite TPv. unfold RERRNO, RATP. f_equal; lia. }
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|]. split; [exact Henv'|].
  split; [exact Hfr|].
  split.
  { eapply keeps_of_munch_r; [exact MU| exact WM|]. intros x Rx Kx. apply outside_of_forall_r.
    intros iv Hiv Hx. apply Kx. clear Kx. unfold fp_of. apply outside_of_forall_r.
    intros jv Hjv Hy. apply in_map_iff in Hjv as ([[bq Aq] nq] & <- & Hq). cbn [fst snd] in Hy.
    destruct (rt_block c s m (O1 ++ ((bp, A), k) :: O2) sp tp lo (rblk ((bq, Aq), nq)) E1
                ltac:(apply in_or_app; left; apply in_map; apply in_app_or in Hq as [Hq|Hq]; apply in_or_app;
                      [left; exact Hq| right; right; exact Hq]))
      as (_ & QS & QLO & QIMG).
    unfold rblk, blk_addr, blk_size in QS, QLO, QIMG. cbn [fst snd] in QS, QLO, QIMG.
    destruct (rt_own_apart c s m O1 O2 ((bp, A), k) ((bq, Aq), nq) sp tp lo E1 Hq) as [AP|AP];
      unfold raddr in AP; cbn [fst snd] in AP;
      destruct Hiv as [<-|[<-|[<-|[]]]]; cbn [fst snd] in Hx; rewrite ?TPv in Hx; unfold RATP in Hx; lia. }
  destruct a as [e0|bs]; cbn [P.Drv_sys.read_ret].
  - split; [eapply wr_at_transport; [exact WR| exact WM]| reflexivity].
  - destruct AR as (RW' & _ & LB).
    pose proof (zbytes_unsigned_r bs) as ZB.
    split; [eapply wr_at_transport; [exact WR| exact WM]|].
    unfold rlen. rewrite length_map. split; [reflexivity|]. split; [lia|]. split.
    + rewrite ZB. apply rw_cells_bytes_at in RW'. cbn [cells_bytes cbytes] in RW'.
      apply bytes_at_app in RW'. exact (proj1 RW').
    + apply Forall_forall. intros x Hx. apply in_map_iff in Hx as (y & <- & _).
      pose proof (bv_unsigned_in_range 8 y) as R. unfold bv_modulus in R. cbn in R. lia.
Qed.

Theorem rt_close_ok : rt_close_spec e raddr rt_env rt_frame fstk.
Proof.
  unfold rt_close_spec, call_contract.
  intros O fd ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
    t5 t6 F fc m c s lo Henv (-> & FD) Hlo Hsp Hfc.
  pose proof Henv as [(errv & ENV) LOSP].
  pose proof ENV as (HP & LXS & ZLS & SEW & SSP & AUX & SPB & B63 & ST & LOC & LOG & ERR & TP & MI).
  assert (E1 : rt_env1 c s m O sp tp lo) by (exists errv; exact ENV).
  assert (TPv : bv_unsigned tp = RATP) by (rewrite TP; apply unsigned_lit; unfold RATP; lia).
  assert (GT : (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo) by (unfold GLOBALS_TOP in LOG; lia).
  unfold raddr in *. cbn [snd] in *.
  rewrite E_CLOSE. unfold s_close_c.
  apply implM_sysk.
  pose proof (P.Drv_sys.close_spec ra sp gp tp t0 t1 t2 s0 s1 (wz fd) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                s10 s11 t3 t4 t5 t6 F fc m fd errv lo ST ERR MI eq_refl
                ltac:(lia)
                ltac:(lia)
                ltac:(rewrite TPv; unfold RATP; lia)
                ltac:(rewrite TPv; unfold RATP; lia)) as CL.
  apply impl_enode_inv_r in CL. eapply evt_mono; [exact CL|]. intros ms1 [Hat Hk]. split; [exact Hat|].
  intros rsp a Hdec. apply implM_ret. eapply evt_mono; [exact (Hk rsp a Hdec)|]. intros ms' POST.
  destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> &
                    MU & WM & MI' & ST' & ERR').
  destruct (rt_env_sys c s m m' O sp tp lo (P.Drv_sys.close_errno a errv)
              [(bv_unsigned sp - 32, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]
              Henv MU WM MI' ST' ERR') as [Henv' Hfr].
  { apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]; unfold sys_ok; cbn [fst snd].
    - left. lia.
    - right; left. rewrite TPv. unfold RERRNO, RATP. f_equal; lia. }
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|]. split; [exact Henv'|].
  split; [exact Hfr|].
  split; [| exact I].
  eapply keeps_of_munch_r; [exact MU| exact WM|]. intros x Rx Kx. apply outside_of_forall_r.
  intros iv Hiv Hx. apply Kx. clear Kx. unfold fp_of. apply outside_of_forall_r.
  intros jv Hjv Hy. apply in_map_iff in Hjv as ([[bq Aq] nq] & <- & Hq). cbn [fst snd] in Hy.
  destruct (rt_block c s m O sp tp lo (rblk ((bq, Aq), nq)) E1 ltac:(apply in_or_app; left; apply in_map; exact Hq))
    as (_ & QS & QLO & QIMG).
  unfold rblk, blk_addr, blk_size in QS, QLO, QIMG. cbn [fst snd] in QS, QLO, QIMG.
  destruct Hiv as [<-|[<-|[]]]; cbn [fst snd] in Hx; rewrite ?TPv in Hx; unfold RATP in Hx; lia.
Qed.

(** lps #2049, the harness's v6 file pass: __errno_location() at the instance answers the errno cell RERRNO
    (the environment's tp is RATP; ZL2L/RtMemcmp.errno_loc_spec_rt) and changes nothing *)
Theorem rt_errno_ok : rt_errno_spec raddr rt_env rt_frame fstk RERRNO.
Proof.
  unfold rt_errno_spec, call_contract.
  intros O xe ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m c s lo Henv HXE Hlo Hsp Hfc.
  pose proof Henv as [(errv & ENV) LOSP].
  pose proof ENV as (HP & LXS & ZLS & SEW & SSP & AUX & SPB & B63 & ST & LOC & LOG & ERR & TP & MI).
  assert (TPv : bv_unsigned tp = RATP) by (rewrite TP; apply unsigned_lit; unfold RATP; lia).
  apply implM_ret. change (rt_fcallee_pc RFErrno) with RtMemcmp.RT_ERRNO_LOC.
  eapply evt_mono; [apply (RtMemcmp.errno_loc_spec_rt ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                             s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m)|].
  intros ms' (a0' & -> & Ha0).
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|]. split; [exact Henv|].
  split; [apply r_frame_refl|]. split; [intros x _; split; [reflexivity| tauto]|].
  cbv beta. split; [| exact HXE].
  apply bv_eq. rewrite Ha0, TPv, unsigned_lit by (unfold RERRNO; lia).
  unfold RATP, RERRNO. reflexivity.
Qed.

(** getcwd(buf, 2): the model's effect as C's (ZL2/RtMSpec's s_getcwd, word for word); the buffer is picked *)
Definition dec_getcwd_c (buf : Z) (rsp : resp) : option bool :=
  match dec_read buf 2 rsp with
  | Some (RdErr e) => Some (e =? LinuxProcessSemantics.LinuxProcessSem.State.ERANGE)
  | Some (RdData _) => Some false
  | None => None
  end.

Definition s_getcwd_c : M PState bool :=
  Monad.mbind (Monad.mpick 1) (fun buf =>
  Monad.mbind (Monad.msys (NGetcwd (hd 0 buf) 2) (dec_getcwd_c (hd 0 buf))) (fun a => Monad.mret a)).

(** the refinement answers a one-value pick with the machine's value *)
Lemma implM_pick1 : forall {A} (k : list Z -> M PState A) (a : Z) (s : PState) Q ms,
  implM psegs (k [a]) s Q ms -> implM psegs (Monad.mbind (Monad.mpick 1) k) s Q ms.
Proof. intros A k a s Q ms H. unfold implM, Monad.mbind, Monad.mpick in *. cbn. exists [a]. exact H. Qed.

Hypothesis E_GETCWD : e_getcwd e = s_getcwd_c.
Hypothesis FSTK_GETCWD : 4144 <= fstk RFGetcwd.

(** lps #2049, the harness's file pass: getcwd(buf, 2) at the instance (ZL2L/RtSysW's getcwd walk): the errno
    cell is RERRNO; after a NULL answer it holds an errno value (the syscall's, or ENOENT) *)
Theorem rt_getcwd_ok : rt_getcwd_spec e raddr rt_env rt_frame rt_client fstk RERRNO.
Proof.
  unfold rt_getcwd_spec, call_contract.
  intros O B ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
    t5 t6 F fc m c s lo Henv (-> & -> & SPBB & (jk & JK) & CLI) Hlo Hsp Hfc.
  pose proof Henv as [(errv & ENV) LOSP].
  pose proof ENV as (HP & LXS & ZLS & SEW & (GOT & GUARD) & AUX & SPB & B63 & ST & LOC & LOG & ERR & TP & MI).
  assert (E1 : rt_env1 c s m O sp tp lo) by (exists errv; exact ENV).
  assert (TPv : bv_unsigned tp = RATP) by (rewrite TP; apply unsigned_lit; unfold RATP; lia).
  assert (GT : (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo) by (unfold GLOBALS_TOP in LOG; lia).
  pose proof (rw_cells_bound _ _ _ _ JK) as JKB. cbn [cells_size csize] in JKB.
  (* the buffer is below 2^63: in the frame below the stack base, or in one of the client's blocks *)
  assert (BT : B + 2 <= 2 ^ 63).
  { destruct CLI as [(C1 & C2)|[(b & Hb & C1 & C2)|(C1 & _)]]; [| | lia].
    - lia.
    - destruct (rt_block c s m O sp tp lo b E1 ltac:(apply in_or_app; right; exact Hb)) as (_ & _ & K & _). lia. }
  assert (UB : bv_unsigned (wz B) = B) by (apply unsigned_lit; lia).
  rewrite E_GETCWD. unfold s_getcwd_c.
  apply (implM_pick1 _ B). cbn [hd].
  apply implM_sysk.
  pose proof (RtSysW.getcwd_spec2 ra sp gp tp t0 t1 t2 s0 s1 (wz B) (wz 2) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                s9 s10 s11 t3 t4 t5 t6 F fc m jk errv (rc_canary c) lo ST ltac:(rewrite UB; exact JK) ERR GOT GUARD MI
                eq_refl
                ltac:(rewrite UB; lia)
                ltac:(rewrite UB; lia)
                ltac:(lia)
                ltac:(rewrite TPv; unfold RATP; lia)
                ltac:(rewrite UB, TPv; unfold RATP; lia)
                ltac:(unfold P.Drv_sys.ssp_guard; lia)
                ltac:(rewrite TPv; unfold P.Drv_sys.ssp_guard, RATP; lia)
                ltac:(rewrite TPv; unfold P.Drv_sys.got_ssp, RATP; lia)
                ltac:(rewrite TPv; unfold RATP; lia)) as GW.
  rewrite UB in GW.
  apply impl_enode_inv_r in GW. eapply evt_mono; [exact GW|]. intros ms1 [Hat Hk]. split; [exact Hat|].
  intros rsp a Hdec. unfold dec_getcwd_c in Hdec.
  destruct (dec_read B 2 rsp) as [ra'|] eqn:DR; [| discriminate Hdec].
  apply implM_ret. eapply evt_mono; [exact (Hk rsp ra' DR)|]. intros ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> &
                    MU & WM & MI' & ST' & CASE).
  rewrite ?UB in MU, CASE.
  (* the errno cell after the call, and the buffer's two bytes *)
  assert (AFTER : exists x : word, rw_cells psegs m' (errno_addr tp) [C4 x]
            /\ (exists jk', rw_cells psegs m' B [CB 2 jk'])
            /\ (a0' = wz 0 -> bv_unsigned x < 2 ^ 31)
            /\ (a = true <-> (a0' = wz 0 /\ x = wz 34))).
  { destruct ra' as [e0|bs].
    - destruct CASE as (A0 & JK' & EX & HE). injection Hdec as <-. exists (wz e0).
      split; [exact EX|]. split; [exists jk; exact JK'|].
      split; [intros _; rewrite unsigned_lit by lia; lia|].
      subst a0'. split.
      + intros H34. apply Z.eqb_eq in H34. subst e0. split; reflexivity.
      + intros (_ & X34). apply Z.eqb_eq. apply (f_equal bv_unsigned) in X34.
        rewrite !unsigned_lit in X34 by lia. exact X34.
    - pose proof (dec_read_Some B 2 rsp (RdData bs) ltac:(lia) DR) as (_ & HL).
      destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Tac.rw_cells_forget _ _ _ _
        (proj1 CASE)) as (jk' & J').
      replace (cells_size [CB (length bs) bs; CB (2 - length bs) (skipn (length bs) jk)]) with 2%nat in J'
        by (cbn [cells_size csize]; lia).
      destruct CASE as (_ & [(A0 & EX)|(A0 & EX)]); injection Hdec as <-; subst a0'.
      + exists (wz 2). split; [exact EX|]. split; [exists jk'; exact J'|].
        split; [intros _; rewrite unsigned_lit by lia; lia|].
        split; [intros H; discriminate H| intros (_ & X2); apply (f_equal bv_unsigned) in X2;
                                          rewrite !unsigned_lit in X2 by lia; lia].
      + exists errv. split; [exact EX|]. split; [exists jk'; exact J'|].
        split; [intros H0; apply (f_equal bv_unsigned) in H0; rewrite !unsigned_lit in H0 by lia; lia|].
        split; [intros H; discriminate H| intros (H0 & _); apply (f_equal bv_unsigned) in H0;
                                          rewrite !unsigned_lit in H0 by lia; lia]. }
  destruct AFTER as (x & EX & (jk' & JK') & XB & XR).
  destruct (rt_env_sys_x c s m m' O sp tp lo x
              [(bv_unsigned sp - 4144, bv_unsigned sp); (B, B + 2); (errno_addr tp, errno_addr tp + 4)] B 2
              Henv MU WM MI' ST' EX) as [Henv' Hfr].
  { apply Forall_cons; [| apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]]; unfold sys_ok; cbn [fst snd].
    - left. left. lia.
    - right. reflexivity.
    - left. right; left. rewrite TPv. unfold RERRNO, RATP. f_equal; lia. }
  { exact CLI. }
  { lia. }
  (* the buffer misses every owned block *)
  assert (BSEP : forall bq Aq nq, In ((bq, Aq), nq) O -> Aq + nq <= B \/ B + 2 <= Aq).
  { intros bq Aq nq Hq.
    destruct (rt_block c s m O sp tp lo (rblk ((bq, Aq), nq)) E1 ltac:(apply in_or_app; left; apply in_map; exact Hq))
      as (_ & _ & QLO & _). unfold rblk, blk_addr, blk_size in QLO. cbn [fst snd] in QLO.
    destruct CLI as [(C1 & C2)|[(b & Hb & C1 & C2)|(C1 & _)]].
    - left. lia.
    - destruct (rt_sep c s m O sp tp lo (rblk ((bq, Aq), nq)) b E1 ltac:(apply in_map; exact Hq) Hb) as [K|K];
        unfold rblk, blk_addr, blk_size in K; cbn [fst snd] in K; lia.
    - lia. }
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|]. split; [exact Henv'|].
  split; [exact Hfr|].
  split.
  { eapply keeps_of_munch_r; [exact MU| exact WM|]. intros y Ry Ky. apply outside_of_forall_r.
    intros iv Hiv Hy. apply Ky. clear Ky. unfold fp_of. apply outside_of_forall_r.
    intros jv Hjv Hz. apply in_map_iff in Hjv as ([[bq Aq] nq] & <- & Hq). cbn [fst snd] in Hz.
    destruct (rt_block c s m O sp tp lo (rblk ((bq, Aq), nq)) E1 ltac:(apply in_or_app; left; apply in_map; exact Hq))
      as (_ & _ & QLO & QIMG).
    unfold rblk, blk_addr, blk_size in QLO, QIMG. cbn [fst snd] in QLO, QIMG.
    pose proof (BSEP bq Aq nq Hq) as BQ.
    unfold raddr in Hz. cbn [snd] in Hz.
    destruct Hiv as [<-|[<-|[<-|[]]]]; cbn [fst snd] in Hy; rewrite ?TPv in Hy; unfold RATP in Hy; lia. }
  cbv beta. exists x. rewrite TPv in EX.
  replace RERRNO with (RATP + -164) by (unfold RERRNO, RATP; lia).
  split; [exact EX|]. split; [exists jk'; exact JK'|]. split; [exact XB| exact XR].
Qed.

(** fstat(fd, &st): the model's effect as C's (ZL2/RtMSpec's s_fstat, word for word); the kernel's buffer is
    picked *)
Definition dec_fstat_c (kb : Z) (rsp : resp) : option bool :=
  match rsp with
  | LinuxProcessSemantics.LinuxProcessSem.State.mkEffectU r [] [] [] [] [] =>
      match errno_of r with
      | Some e => if e =? LinuxProcessSemantics.LinuxProcessSem.State.EBADF then None else Some false
      | None => None
      end
  | LinuxProcessSemantics.LinuxProcessSem.State.mkEffectU r [(a, bs)] [] [] [] [] =>
      if bv_eqb a (Z_to_bv 64 kb) && (bv_unsigned r =? 0) && (Z.of_nat (length bs) =? 128)
      then Some (Uapi.stat_is_reg bs) else None
  | _ => None
  end.

(**         (Fix B): ZL2/RtMSpec's [fstat_kb], word for word: the picked buffer kept in fstat's access range *)
Definition fstat_kb_c (kb : list Z) : Z :=
  if LinuxProcessSemantics.LinuxProcessSem.State.access_okb (Z_to_bv 64 (hd 0 kb)) Uapi.STAT_SIZE then hd 0 kb else 0.

Lemma fstat_kb_c_id : forall b,
  LinuxProcessSemantics.LinuxProcessSem.State.access_okb (Z_to_bv 64 b) Uapi.STAT_SIZE = true -> fstat_kb_c (b :: nil) = b.
Proof. intros b H. unfold fstat_kb_c. cbn [hd]. rewrite H. reflexivity. Qed.

Definition s_fstat_c (fd : Z) : M PState bool :=
  Monad.mbind (Monad.mpick 1) (fun kb =>
  Monad.mbind (Monad.msys (NFstat fd (fstat_kb_c kb)) (dec_fstat_c (fstat_kb_c kb))) (fun a => Monad.mret a)).

(** C's answer is the S_ISREG test of what ZL2L/RtSysW's fstat walk decodes *)
Lemma dec_fstat_c_raw : forall kb rsp a, dec_fstat_c kb rsp = Some a ->
  exists x, RtSysW.dec_fstat_raw kb rsp = Some x
            /\ a = match x with RtSysW.FsErr _ => false | RtSysW.FsData bs => Uapi.stat_is_reg bs end.
Proof.
  intros kb [r ws zs us cs ci] a H. unfold dec_fstat_c in H. unfold RtSysW.dec_fstat_raw.
  destruct ws as [|[a0 bs] [|? ?]]; try discriminate.
  - destruct zs; [|discriminate]. destruct us; [|discriminate]. destruct cs; [|discriminate].
    destruct ci; [|discriminate].
    destruct (errno_of r) as [e0|]; [|discriminate].
    destruct (e0 =? LinuxProcessSemantics.LinuxProcessSem.State.EBADF); [discriminate|].
    injection H as <-. eexists. split; reflexivity.
  - destruct zs; [|discriminate]. destruct us; [|discriminate]. destruct cs; [|discriminate].
    destruct ci; [|discriminate].
    destruct (bv_eqb a0 (Z_to_bv 64 kb) && (bv_unsigned r =? 0) && (Z.of_nat (length bs) =? 128)); [|discriminate].
    injection H as <-. eexists. split; reflexivity.
Qed.

Hypothesis E_FSTAT : forall fd, e_fstat e fd = s_fstat_c fd.
Hypothesis FSTK_FSTAT : 208 <= fstk RFFstat.

(** lps #2049, the harness's file pass: fstat(fd, &st) at the instance (ZL2L/RtSysW's fstat walk): st_mode as the
    kernel's when the call answers 0; a refusal leaves the struct as it was *)
Theorem rt_fstat_ok : rt_fstat_spec e raddr rt_env rt_frame rt_client fstk.
Proof.
  unfold rt_fstat_spec, call_contract.
  intros O fd SB ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
    t5 t6 F fc m c s lo Henv (-> & -> & FD & SPBB & SAL & (jk & JK) & CLI) Hlo Hsp Hfc.
  pose proof Henv as [(errv & ENV) LOSP].
  pose proof ENV as (HP & LXS & ZLS & SEW & (GOT & GUARD) & AUX & SPB & B63 & ST & LOC & LOG & ERR & TP & MI).
  assert (E1 : rt_env1 c s m O sp tp lo) by (exists errv; exact ENV).
  assert (TPv : bv_unsigned tp = RATP) by (rewrite TP; apply unsigned_lit; unfold RATP; lia).
  assert (GT : (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo) by (unfold GLOBALS_TOP in LOG; lia).
  pose proof (rw_cells_bound _ _ _ _ JK) as JKB. cbn [cells_size csize] in JKB.
  pose proof JK as [[[LJK _] _] _]. cbn [cell_wf] in LJK.
  (* the struct is below 2^63: in the frame below the stack base, or in one of the client's blocks *)
  assert (BT : SB + 128 <= 2 ^ 63).
  { destruct CLI as [(C1 & C2)|[(b & Hb & C1 & C2)|(C1 & _)]]; [| | lia].
    - lia.
    - destruct (rt_block c s m O sp tp lo b E1 ltac:(apply in_or_app; right; exact Hb)) as (_ & _ & K & _). lia. }
  (*         (Fix B): the kernel's buffer of fstatat's frame is in fstat's access range *)
  pose proof (rw_cells_below _ _ _ _ MI JK ltac:(cbn; lia)) as TOPSB. cbn [cells_size csize] in TOPSB.
  unfold UTOP in TOPSB.
  pose proof (stk_lo_nonneg _ _ _ _ ST) as LO0.
  assert (ACC : LinuxProcessSemantics.LinuxProcessSem.State.access_okb (Z_to_bv 64 (bv_unsigned sp - 160))
                  Uapi.STAT_SIZE = true).
  { replace Uapi.STAT_SIZE with (bv_unsigned (Z_to_bv 64 Uapi.STAT_SIZE))
      by (unfold Uapi.STAT_SIZE; rewrite unsigned_lit; lia).
    apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Nodes.access_okb_wr;
      unfold LinuxProcessSemantics.LinuxProcessSem.State.TASK_SIZE, Uapi.STAT_SIZE in *; lia. }
  rewrite E_FSTAT. unfold s_fstat_c.
  apply (implM_pick1 _ (bv_unsigned sp - 160)). cbn [hd].
  rewrite (fstat_kb_c_id _ ACC).
  apply implM_sysk.
  pose proof (RtSysW.fstat_spec2 ra sp gp tp t0 t1 t2 s0 s1 (wz fd) (wz SB) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                s9 s10 s11 t3 t4 t5 t6 F fc m fd SB jk errv (rc_canary c) lo ST JK ERR GOT GUARD MI
                eq_refl eq_refl
                ltac:(lia) ltac:(lia) ltac:(lia) SAL ltac:(lia)
                ltac:(rewrite TPv; unfold RATP; lia)
                ltac:(rewrite TPv; unfold RATP; lia)
                ltac:(unfold P.Drv_sys.ssp_guard; lia)
                ltac:(rewrite TPv; unfold P.Drv_sys.ssp_guard, RATP; lia)
                ltac:(rewrite TPv; unfold P.Drv_sys.got_ssp, RATP; lia)
                ltac:(rewrite TPv; unfold RATP; lia)) as GW.
  apply impl_enode_inv_r in GW. eapply evt_mono; [exact GW|]. intros ms1 [Hat Hk]. split; [exact Hat|].
  intros rsp a Hdec. destruct (dec_fstat_c_raw _ _ _ Hdec) as (x & DR & ->).
  apply implM_ret. eapply evt_mono; [exact (Hk rsp x DR)|]. intros ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> &
                    MU & WM & MI' & ST' & CASE).
  (* the errno cell after the call, and st_mode *)
  assert (AFTER : exists x' : word, rw_cells psegs m' (errno_addr tp) [C4 x']
            /\ exists (j1 j2 : list byte) (MODE : Z), rw_cells psegs m' SB [CB 16 j1; C4 (wz MODE); CB 108 j2]
            /\ 0 <= MODE < 2 ^ 32 /\ (a0' = wz 0 \/ a0' = wz (-1))
            /\ ((match x with RtSysW.FsErr _ => false | RtSysW.FsData bs => Uapi.stat_is_reg bs end) = true
                <-> (a0' = wz 0 /\ (Z.land MODE 61440 =? 32768) = true))).
  { destruct x as [e0|bs].
    - destruct CASE as (A0 & JK' & EX & HE). exists (wz e0). split; [exact EX|].
      destruct (RtSysW.cb128_mode _ _ _ _ JK') as (j1 & j2 & J).
      exists j1, j2, (bytes_le_to_Z (firstn 4 (skipn 16 jk))). split; [exact J|].
      split; [apply RtSysW.le4_bound; rewrite firstn_length, skipn_length, LJK; reflexivity|].
      split; [right; exact A0|].
      subst a0'. split; [intros H; discriminate H|].
      intros (H0 & _). apply (f_equal bv_unsigned) in H0. rewrite !unsigned_lit_wrap in H0.
      vm_compute in H0. discriminate H0.
    - pose proof (RtSysW.dec_fstat_raw_Some _ _ _ DR) as [_ LB].
      destruct CASE as (A0 & EX & j1 & j2 & J). exists errv. split; [exact EX|].
      exists j1, j2, (bytes_le_to_Z (firstn 4 (skipn 16 bs))). split; [exact J|].
      split; [apply RtSysW.le4_bound; rewrite firstn_length, skipn_length, LB; reflexivity|].
      split; [left; exact A0|].
      subst a0'.
      change (Uapi.stat_is_reg bs) with (Z.land (bytes_le_to_Z (firstn 4 (skipn 16 bs))) 61440 =? 32768).
      split; [intros H; split; [reflexivity| exact H]| intros (_ & H); exact H]. }
  destruct AFTER as (x' & EX & j1 & j2 & MODE & J & MB & A0 & XR).
  destruct (rt_env_sys_x c s m m' O sp tp lo x'
              [(bv_unsigned sp - 208, bv_unsigned sp); (SB, SB + 128); (errno_addr tp, errno_addr tp + 4)] SB 128
              Henv MU WM MI' ST' EX) as [Henv' Hfr].
  { apply Forall_cons; [| apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]]; unfold sys_ok; cbn [fst snd].
    - left. left. lia.
    - right. reflexivity.
    - left. right; left. rewrite TPv. unfold RERRNO, RATP. f_equal; lia. }
  { exact CLI. }
  { lia. }
  (* the struct misses every owned block *)
  assert (BSEP : forall bq Aq nq, In ((bq, Aq), nq) O -> Aq + nq <= SB \/ SB + 128 <= Aq).
  { intros bq Aq nq Hq.
    destruct (rt_block c s m O sp tp lo (rblk ((bq, Aq), nq)) E1 ltac:(apply in_or_app; left; apply in_map; exact Hq))
      as (_ & _ & QLO & _). unfold rblk, blk_addr, blk_size in QLO. cbn [fst snd] in QLO.
    destruct CLI as [(C1 & C2)|[(b & Hb & C1 & C2)|(C1 & _)]].
    - left. lia.
    - destruct (rt_sep c s m O sp tp lo (rblk ((bq, Aq), nq)) b E1 ltac:(apply in_map; exact Hq) Hb) as [K|K];
        unfold rblk, blk_addr, blk_size in K; cbn [fst snd] in K; lia.
    - lia. }
  unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|]. split; [exact Henv'|].
  split; [exact Hfr|].
  split.
  { eapply keeps_of_munch_r; [exact MU| exact WM|]. intros y Ry Ky. apply outside_of_forall_r.
    intros iv Hiv Hy. apply Ky. clear Ky. unfold fp_of. apply outside_of_forall_r.
    intros jv Hjv Hz. apply in_map_iff in Hjv as ([[bq Aq] nq] & <- & Hq). cbn [fst snd] in Hz.
    destruct (rt_block c s m O sp tp lo (rblk ((bq, Aq), nq)) E1 ltac:(apply in_or_app; left; apply in_map; exact Hq))
      as (_ & _ & QLO & QIMG).
    unfold rblk, blk_addr, blk_size in QLO, QIMG. cbn [fst snd] in QLO, QIMG.
    pose proof (BSEP bq Aq nq Hq) as BQ.
    unfold raddr in Hz. cbn [snd] in Hz.
    destruct Hiv as [<-|[<-|[<-|[]]]]; cbn [fst snd] in Hy; rewrite ?TPv in Hy; unfold RATP in Hy; lia. }
  cbv beta. exists j1, j2, MODE. split; [exact J|]. split; [exact MB|]. split; [exact A0| exact XR].
Qed.

End WithCeiling.
