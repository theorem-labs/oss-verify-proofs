(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ITree ITreeFO Nodes RegsEquiv RegsEquivFO.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import TopLevel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzEq Require Import GzCanon WordRun PDW PDNodes.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section Row.
(** The canonical trace at a driver-open answer and a harness word ([GzCanon.ctraceG_of] at argv and the file
    system). *)
Variable ct_of : bool -> list bool -> option ctraceG.

Definition Xw (w : list bool) (tr : list event) : Prop :=
  exists ct, ct_of (negb (hd false w)) (tl w) = Some ct /\ tr = cg_events ct.

Definition canon_of (tr : list event) : Prop :=
  exists ok w ct, ct_of ok w = Some ct /\ is_prefix tr (cg_events ct).

Theorem row_of_twfW : forall segs pc ph lim en inp {R} (t : itree node (exc R)) Q P,
  in_channel_reader inp = true ->
  impl segs (at_node segs) t Q (ms0 segs pc ph en inp) ->
  leaves_unreachable_m nstep t (mo0 segs lim en inp) ->
  tsafe nstep nsafe t (mo0 segs lim en inp) ->
  tsafe nstep no_enomemG t (mo0 segs lim en inp) ->
  (forall w, twfW no_enomemG (Xw w) t (mo0 segs lim en inp) w [] P) ->
  (forall tr, bh_traces (run_scfg alloc_forced_cfg (mkImage segs pc ph) lim en inp) tr <-> canon_of tr)
  /\ ~ bh_errors (run_scfg alloc_forced_cfg (mkImage segs pc ph) lim en inp).
Proof.
  intros segs pc ph lim en inp R t Q P Hrdr Himpl Hl Hs Hne Htw. rewrite run_scfg_eq. cbn [bh_traces bh_errors].
  (* the tree over [segs], carried to the run's list [vs] = [segs ++ tail] *)
  match goal with |- context [reaches_error_cfg (segs ++ ?tl) _ _] => set (tail := tl) in * end.
  pose proof (impl_lift segs tail t Q (ms0 segs pc ph en inp) (vdso_nonexec _ _ _) Himpl) as Himpl'.
  rewrite set_rom_ms0 in Himpl'. clear Himpl.
  set (vs := segs ++ tail) in *.
  set (mo := mo0 segs lim en inp) in *.
  set (ms := init_ms vs pc ph (en_sp en) (en_mmap_base en) (en_draw en) inp) in *.
  assert (Hmi : minv mo) by (apply mo0_minv; exact Hrdr).
  assert (HPn : tsafe nstep PnG t mo) by (apply tsafe_PnG; [exact Hs| exact Hne| exact Hmi| apply mo0_not_halted]).
  assert (HT : tree_at vs (at_node vs) nstep minv nsafe t
                 (fun r ms' => exists msp, ms' = set_rom (OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Common.PropExec.seg_rom vs) msp /\ Q r msp) ms mo).
  { split; [exact Himpl'|]. split; [exact Hl|]. split; [apply mo0_not_halted|]. split; [exact Hmi| exact Hs]. }
  pose proof (nodes_sound_fo vs) as NS.
  destruct (init_behaviour_eqv_cfg vs alloc_forced_cfg pc ph (en_sp en) (en_mmap_base en) (en_draw en) inp mo)
    as (Htr & Herr & _ & _).
  change (init_ms vs pc ph (en_sp en) (en_mmap_base en) (en_draw en) inp) with ms in Htr, Herr.
  split.
  - intros tr. rewrite (Htr tr). split.
    + intros Hobs.
      destruct (impl_run_traces_sub_cfg alloc_forced_cfg node vs (at_node vs) nstep nexit minv nsafe NS t _ ms mo
                  Himpl' Hl (mo0_not_halted _ _ _ _) Hmi Hs tr Hobs) as (full & Hf & Hp).
      destruct (ttrace_wtrace t mo full Hf) as (w & Hw).
      pose proof (twfW_wtexit no_enomemG (Xw w) t mo w [] P full (Htw w) HPn (wtrace_wtexit t mo w full Hl Hw)) as Hx.
      destruct Hx as (ct & Hct & Efull). cbn [app] in Efull.
      exists (negb (hd false w)), (tl w), ct. split; [exact Hct|]. rewrite <- Efull. exact Hp.
    + intros (ok & w & ct & Hct & Hp).
      destruct (word_run vs t _ ms mo (negb ok :: w) HT) as (full & c' & Hstar & Hw).
      pose proof (twfW_wtexit no_enomemG (Xw (negb ok :: w)) t mo (negb ok :: w) [] P full (Htw _) HPn
                    (wtrace_wtexit t mo _ full Hl Hw)) as Hx.
      destruct Hx as (ct' & Hct' & Efull). cbn [hd tl app] in Hct', Efull. rewrite negb_involutive, Hct in Hct'.
      injection Hct' as <-. exists full, c'. split; [exact Hstar|]. rewrite Efull. exact Hp.
  - rewrite Herr.
    exact (impl_run_safe2_cfg alloc_forced_cfg node vs (at_node vs) nstep nexit minv nsafe NS t _ ms mo
             Himpl' Hl (mo0_not_halted _ _ _ _) Hmi Hs).
Qed.

End Row.
