(* SPDX-License-Identifier: MIT *)
(** The resource bound along an allocation chain: if every step of [MChain.mchain A l A'] had room in the bound reached
    so far ([rooms]), the bound advanced by [rb_malloc] along the sizes holds at the end.  Generic (any chain), from the
    allocator model's [malloc_leaf04_res]; used for OBLIGATION4's resource clause (ff_get_buffer's ten allocations). *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YM06 YM02 YO0i YO0f YM05 YO0r.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d YO02 YO0n YO0p YO03 YO0m YO0o.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain.
Import ListNotations.
Open Scope Z_scope.
Section a. Context {fx : LinuxProcessSemantics.Common.PropExec.FPState} {rc : YM05.RunCeil}.
Fixpoint rooms (b : rbound) (l : list Z) : Prop :=
  match l with [] => True | n :: l' => room b n /\ rooms (rb_malloc b n) l' end.
Lemma mchain_res : forall A l A', OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang.MChain.mchain A l A' -> forall b, WF A -> res_ok A b ->
  rooms b (map snd l) -> res_ok A' (fold_left rb_malloc (map snd l) b).
Proof.
intros A l A' H. induction H as [A|A p n A1 l A' Hs Hc IH]; intros b HW HR Hr; [exact HR|].
cbn [map fold_left rooms snd] in Hr |- *. destruct Hr as [Hr1 Hr2].
destruct Hs as (HW1 & (tr & Hp) & _).
destruct (malloc_leaf04_res A b n tr (Some p) A1 HW HR Hr1 Hp) as [_ HR1].
exact (IH (rb_malloc b n) HW1 HR1 Hr2).
Qed.
(* the allocator state is [bounded] when its resources fit a bound with room left (via proof-kit's [bounded_of_live]):
   gives [bounded] after fuzz_get_buffer2, whose contract exports [res_ok] but not [bounded] *)
Lemma bounded_of_room : forall s b n, WF s -> res_ok s b -> room b n -> bounded s.
Proof.
intros s b n HW HR Hm. apply bounded_of_live; [exact HW|].
destruct HR as (HII & B1 & B2 & B3 & B4).
pose proof (shcap_ok s HII) as Sc. pose proof (shcap_mono _ _ B3) as Sm.
pose proof HII as (NN & Hsh & _ & _ & Hres & _).
pose proof (LIVE_UB_ok s NN) as L. unfold LIVE_UB in L. rewrite Hres in L.
destruct Hm as (_ & R1 & _).
assert (Mx : 0 <= Z.max MMAX (page_round (n + IB + UNIT))) by (unfold MMAX; lia).
set (q := 2 ^ YO0j.shift s) in *. set (k := shcap (hand s)) in *. set (k' := shcap (rb_hand b)) in *.
unfold MG_LIVE, PGSZ in *. lia.
Qed.
End a.
Print Assumptions mchain_res.
Print Assumptions bounded_of_room.
