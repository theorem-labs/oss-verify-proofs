(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/UnpW/I7Z/S_MatchL.v, SHA-256
   eeae3b177e7433380ca231b7a63c99ee51bafc99fcb701ce002ddb111e138a19; stated over the image's own segments in place of
   one run's; names of files that are joined now; lemmas name the section variables that they use. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/UnpW/I7Z/S_MatchL.v, SHA-256
   eea5a0bcc9cc7b4b5ca5c51b89838370d87eafac0e3528f87ddf065d591b523c; with the module paths of this target. *)

Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK.IConj.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK.IConj.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
Require Import
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.ZIface.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.InflateState.
Require
OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel.InflateInvTabAndInflateInv.
Import InflateInvTabAndInflateInv.InflateInv.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require WalkBasicsAndTraceLemmas_SeqExec. Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_SeqExec.CatExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require AsanTraceLemmas_Writes. Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS.AsanTraceLemmas_Writes.CatSim.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require WalkBasicsAndTraceLemmas_SeqExec. Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.WalkBasicsAndTraceLemmas_SeqExec.SeqExec.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.StoreOkAnd2More.
Import StoreOkAnd2More.StoreOk.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require TraceLemmas_Files. Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.TraceLemmas_Files.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.UnpW.I7Z.SBase.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
#[local] Existing Instance fx0.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

Ltac modes_cbv := cbv [HEAD FLAGS TIME OS EXLEN EXTRA NAME COMMENT HCRC DICTID DICT TYPE TYPEDO STORED COPY_ COPY TABLE LENLENS CODELENS LEN_ LEN LENEXT DIST DISTEXT MATCH LIT CHECK LENGTH DONE BAD MEM SYNC] in *.
Ltac mode_get Mo := clear - Mo; unfold MODE in Mo; icx_cbn;
  repeat match goal with H : _ /\ _ |- _ => destruct H end; assumption.
Ltac mode_vacuous := let HE := fresh "HE" in intros HE; exfalso;
  repeat match goal with H : _ |- _ => lazymatch H with HE => fail | _ => clear H end end;
  unfold codes_liveP in *; modes_cbv; lia_std.

Ltac prog_transfer P :=
  first [ exact P
        | let P1 := fresh in let P2 := fresh in let P3 := fresh in
          dand P as (P1 & P2 & P3); unfold PROG; icx_cbn; split; [exact P1 | split; [exact P2 |]];
          first [ exact P3
                | let E := fresh in let C := fresh in
                  destruct P3 as [E | [E C]];
                  first [ left; exact E
                        | right; split; [exact E | clear - C; modes_cbv; lia_std]
                        | exfalso; clear - C; modes_cbv; lia_std ] ] ].

Lemma sinv_bad_of : forall cx st lf cf, sinv cx st lf cf -> sinv cx (bad_of st) lf cf.
Proof.
  intros cx st lf cf (R & W & P & Mo). destruct cx, st. unfold sinv, bad_of in *. icx_cbn.
  split; [exact R | split; [exact W | split; [unfold PROG in P; icx_cbn; prog_transfer P |]]].
  dand Mo as (Mr & Mf & Mrest). unfold MODE in *. icx_cbn.
  split; [unfold reach; cbv [HEAD DICTID MEM BAD]; right; lia_std |].
  split; [intros Hf; destruct (Mf Hf) as [_ Hc]; split; [right; reflexivity | exact Hc] |].
  clear. split_conj; mode_vacuous.
Qed.
Lemma meas_bad_of : forall cx st, meas cx (bad_of st) + rank (t_mode st) = meas cx st.
Proof. intros cx st. destruct cx, st. unfold meas, Wm, bad_of. icx_cbn. change (rank BAD) with 0. lia_std. Qed.

Lemma zfupd_byte : forall (f : Z -> Z) i v lo hi,
  (forall j, lo <= j < hi -> 0 <= f j < 256) -> 0 <= v < 256 -> forall j, lo <= j < hi -> 0 <= zfupd f i v j < 256.
Proof. intros f i v lo hi Hf Hv j Hj. unfold zfupd. destruct (Z.eqb_spec j i); [lia_std | apply Hf; lia_std]. Qed.

Definition st_upd (st : ist) (m copy len' : Z) : ist :=
  IST m (t_last st) (t_flags st) (t_cin st) (t_cout st + copy) (t_hold st) (t_bits st) (t_out st) (t_ret st)
      len' (t_offset st) (t_extra st) (t_lc st) (t_dc st) (t_lb st) (t_db st)
      (t_ncode st) (t_nlen st) (t_ndist st) (t_shave st) (t_nx st) (t_whave st) (t_wnext st).

Lemma sinv_upd : forall cx st lf cf m copy len',
  sinv cx st lf cf -> (t_mode st = MATCH \/ t_mode st = LIT) ->
  1 <= copy -> copy <= c_osz cx - t_cout st -> 0 <= len' -> len' <= t_length st ->
  ((m = MATCH /\ t_mode st = MATCH /\ 1 <= len') \/ m = LEN) ->
  sinv cx (st_upd st m copy len') lf cf /\ meas cx (st_upd st m copy len') < meas cx st.
Proof.
  intros cx st lf cf m copy len' (R & W & P & Mo) Hmode Hc1 Hc3 Hl1 Hl2 Hm.
  destruct cx as [u p q n ob osz w cin0 cout0 W0 K0 zc].
  destruct st as [mode last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext].
  unfold sinv, st_upd, meas, Wm in *. icx_cbn.
  unfold RNG in R. icx_cbn. destr_conj R.
  unfold PROG, Wm in P. icx_cbn. dand P as (P1 & P2 & P3).
  assert (Mr : reach mode) by mode_get Mo.
  assert (Mf : flags = -1 -> (mode = HEAD \/ mode = BAD) /\ cout = 0) by mode_get Mo.
  assert (Mlive : codes_liveP mode -> tables_live (ICX u p q n ob osz w cin0 cout0 W0 K0 zc)
            (IST mode last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) cf) by mode_get Mo.
  assert (Mma : mode = MATCH -> 1 <= length /\ length < 65536 /\ offset < 98304) by mode_get Mo.
  clear Mo.
  assert (Hfl : flags <> -1) by (intros E; destruct (Mf E) as [HM _]; clear - HM Hmode; cbv [MATCH LIT HEAD BAD] in *; lia_std).
  assert (TL : tables_live (ICX u p q n ob osz w cin0 cout0 W0 K0 zc)
            (IST mode last flags cin cout hold bits out ret length offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) cf)
    by (apply Mlive; clear - Hmode; unfold codes_liveP; cbv [MATCH LIT LEN_] in *; lia_std).
  assert (HMA : m = MATCH -> 1 <= len' /\ len' < 65536 /\ offset < 98304)
    by (intros E; destruct Hm as [(_ & E2 & E3) | E'];
        [dand (Mma E2) as (A1 & A2 & A3); clear - A2 A3 E3 Hl2; lia_std | clear - E E'; cbv [MATCH LEN] in *; lia_std]).
  clear Mma.
  split; [split; [| split; [exact W | split]] |].
  - clear W P1 P2 Mr Mf Mlive TL HMA. unfold RNG. icx_cbn. split_conj; try assumption; try lia_std.
  - clear - P1 P2 P3 Hc1 Hmode Hm. unfold PROG, Wm. icx_cbn.
    split; [lia_std | split; [lia_std |]].
    first [ exact P3 | destruct Hmode as [-> | ->]; destruct Hm as [(-> & _) | ->]; modes_cbv; lia_std ].
  - clear W P1 P2 P3. unfold MODE. icx_cbn.
    split; [clear - Hm; unfold reach; cbv [HEAD DICTID MEM MATCH LEN] in *; lia_std |].
    split; [intros E; exfalso; exact (Hfl E) |].
    split_conj; first [ intros _; exact TL | exact HMA
                      | destruct Hm as [(-> & _) | ->]; mode_vacuous ].
  - clear - Hm Hmode Hc1. assert (rank m <= 18) by (destruct Hm as [(-> & _)| ->]; [change (rank MATCH) with 14 | change (rank LEN) with 18]; lia_std).
    assert (13 <= rank mode) by (destruct Hmode as [-> | ->]; [change (rank MATCH) with 14 | change (rank LIT) with 13]; lia_std). lia_std.
Qed.

