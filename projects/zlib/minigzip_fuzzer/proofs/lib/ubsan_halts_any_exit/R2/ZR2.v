(** * R2.ZR2 — R2RT's body in ZRun's words (pc-inflate, 2026-11-03; R2L's RT half for minigzip's halts row)

    From RT's one inflate call at windowBits 31 that consumes all of F and decodes it to x (the R2L premise):
    - [z_fmagic]: F starts with 31 139 (from its first four bytes);
    - [z_dec]: the zmodel's one call at gz_look's handle decodes F to x, for every junk and block (B3, ZB3.b3);
    - [z_r2fit]: every session from that handle agrees with the one call (Z1, Z5Close.Z1_closed), in r2_fit's shape
      (       's Mg3/MgRInv), with the room premise of 16:20Z;
    - istep_fit / istep_prog are ZD3.z_istep. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import ZIface InflateState InflateInvCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Base.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require ZRepro.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import IRealS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.R2 Require Import ZRun.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.R2 Require ZD0 ZB3Top ZB3 Z5Fin Z5Close ZD3.
Import ListNotations.
Local Open Scope Z_scope.

Lemma last_cases : forall (l : list Z) d, last l d = d \/ In (last l d) l.
Proof.
  induction l as [|a l IH]; intros d; [left; reflexivity|].
  destruct l as [|b l']; [right; left; reflexivity|].
  destruct (IH d) as [E | E]; [left; exact E | right; right; exact E].
Qed.

Lemma head4 : forall F : list Z, firstn 4 F = [31; 139; 8; 0] ->
  2 <= zlength F /\ nth 0 F 0 = 31 /\ nth 1 F 0 = 139 /\ nth 2 F 0 = 8 /\ nth 3 F 0 = 0.
Proof.
  intros F H. destruct F as [|a [|b [|c [|d F']]]]; cbn in H; try discriminate H.
  injection H as -> -> -> ->. unfold zlength. cbn [length nth]. rewrite !Nat2Z.inj_succ. lia.
Qed.

Check 8001%nat.

(** B3 at RT's init pair *)
Theorem z_dec : forall F x s' z',
  ZRepro.zr_inf_call 0 ZB3Top.rt_st31 ZB3Top.rt_z31 F (zlength x) = Some (Base.Z_STREAM_END, zlength F, s', z', x) ->
  firstn 4 F = [31; 139; 8; 0] -> zlength x < 2 ^ 31 -> zlength F < 2 ^ 32 -> Forall (fun b => 0 <= b < 256) F ->
  forall (ptr : Type) (j : list Z) (p : ptr), zdec31 j p F x.
Proof.
  intros F x s' z' E H4 Hx HF Hb ptr j p.
  destruct (head4 F H4) as (_ & _ & _ & H2 & H3).
  assert (Hx0 : 0 <= zlength x) by (unfold zlength; lia).
  exact (ZB3.b3 F x s' z' Hb HF (conj Hx0 Hx) H2 H3 E ptr j p).
Qed.

Check 8002%nat.

(**        's r2_fit, in ZRun's words, with the 16:20Z room premise *)
Theorem z_r2fit : forall (ptr : Type) (F x j : list Z) (p : ptr) ops i u codes outs,
  zdec31 j p F x -> Forall (fun b => 0 <= b < 256) F -> zlength F < 2 ^ 32 ->
  zi_run (i0 j p) [] ops = (i, u, codes, outs) ->
  (exists rest, F = zi_fed ops ++ rest) ->
  Forall (fun o => 0 < zop_ao o < 2 ^ 32) ops ->
  Forall (fun o => zlength x + zop_ao o < 2 ^ 32) ops ->
  (last codes Z_OK = Z_OK \/ last codes Z_OK = Z_BUF_ERROR \/ last codes Z_OK = Z_STREAM_END
   \/ last codes Z_OK = Z_MEM_ERROR)
  /\ (exists t, x = outs ++ t)
  /\ (last codes Z_OK = Z_STREAM_END -> u = [] /\ zi_fed ops = F).
Proof.
  intros ptr F x j p ops i u codes outs D Hb HF E (rest & Hr) Hao Hx.
  assert (Pre : exists rest, zi_fed ops ++ rest = F) by (exists rest; symmetry; exact Hr).
  destruct (Z5Close.Z1_closed ZD0.UI0_ok ptr F x j p ops i u codes outs D Hb HF Pre Hao Hx E)
    as ((A & _) & (y & B) & C & _).
  split; [| split].
  - destruct (last_cases codes Z_OK) as [L | L]; [left; exact L|].
    rewrite Forall_forall in A. exact (A _ L).
  - exists y. symmetry. exact B.
  - intros L. destruct (last_cases codes Z_OK) as [L0 | L0].
    + rewrite L in L0. cbv in L0. discriminate L0.
    + rewrite L in L0. destruct (C L0) as (_ & U & Fd). split; [exact U | exact Fd].
Qed.

Check 8003%nat.
