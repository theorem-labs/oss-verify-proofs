(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YO09.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
From OSSVerify.Proofs.libreac.fuzz_ctrl.lib Require B.Reusable.YZ00.
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Specs Run.
From OSSVerify.Proofs.libreac.fuzz_ctrl.lib.A.Reusable Require Import YK15 YM02.
From OSSVerify.Proofs.libreac.fuzz_ctrl.lib.A.Reusable Require Import YO0i YO0f YO0d YO05
YO0p YO0j YO0m YO0l YO0n YO0k YO0o.
From OSSVerify.Proofs.libreac.fuzz_ctrl.lib Require Import B.Reusable.YM05.
From OSSVerify.Proofs.libreac.fuzz_ctrl.lib.A Require Import AllocSlots.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.
Record lleaf := LL { ll_ret : Z; ll_fs : Fs; ll_out : list byte }.
Class lib_shape := {
LIBK : list byte -> Fs -> (lleaf -> TSet) -> TSet;
LIBK_ext : forall pl fs K K', (forall l, t_eq (K l) (K' l)) -> t_eq (LIBK pl fs K) (LIBK pl fs K');
lib_delta : Z -> sbound -> sbound;
lib_room : sbound -> Z -> Prop
}.
Section a. Context {fx : YK11.FPState} {rc : YM05.RunCeil} {LS : lib_shape}.
Fixpoint lib_iter (pl : list byte) (j : nat) (K : Fs -> TSet) (fs : Fs) : TSet :=
match j with
| O => K fs
| S j' => LIBK pl fs (fun l => lib_iter pl j' K (ll_fs l))
end.
Definition run_tail (m : nat) (fs : Fs) : TSet :=
match m with O => ex 0 fs | S _ => wr ch_stdout (concat (repeat line0 m)) (ex 0 fs) end.
Definition run_shape (pl : list byte) (k : nat) (fs : Fs) : TSet :=
match k with
| O => ex 0 fs
| S k' => LIBK pl fs (fun l => wr ch_stdout line0 (lib_iter pl k' (run_tail k') (ll_fs l)))
end.
Fixpoint rb_calls (n : Z) (k : nat) (b : sbound) : sbound :=
match k with O => b | S k' => rb_calls n k' (lib_delta n b) end.
Fixpoint room_calls (n : Z) (k : nat) (b : sbound) : Prop :=
match k with O => True | S k' => lib_room b n /\ room_calls n k' (lib_delta n b) end.
End a.
