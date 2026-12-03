(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Frame Cells Step Arr Exec Tac ImageA SysStep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_iface D_defs D_kit D_libiface D_clx D_trpro X_atexit X_atx X_xdefs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Import ListNotations.
Open Scope Z_scope.

Definition trinit_fp (sp : Z) : list (Z * Z) :=
  [(sp - 128, sp); (TR_LATCH, TR_LATCH + 1); (ATX + 8, ATX + 12); (ATX_F1, ATX_F1 + 8); (ATX_A1, ATX_A1 + 8)].

Lemma trinit_walk : forall (sp lo cp L pp plen : Z) (ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (k : atx_phase) (fin : byte) (p1 p2 : list byte) (f1 g1 : word) (cdt thr sec : byte) (tm1 : word),
  stk bsegs m lo sp -> SEGTOP_A <= lo -> lo + 0x1000 <= sp -> sp mod 16 = 0 -> sp < 2^47 ->
  0 < cp < 2^47 -> 0 <= L < 32768 -> 0 < pp < 2^47 -> 0 <= plen < 2^26 ->
  rw_cells bsegs m TR_LATCH [C1 (Z_to_bv 8 (atx_latch k))] ->
  rw_cells bsegs m ATX (atexit_cells fin p1 p2 (atx_slot k) BUILTIN 0 E_CALL) -> fin = Z_to_bv 8 0 ->
  rw_cells bsegs m ATX_F1 [C8 f1] -> rw_cells bsegs m ATX_A1 [C8 g1] -> (k = AXP2 -> f1 = Z_to_bv 64 E_CALL /\ g1 = Z_to_bv 64 E_GUARD) ->
  rw_cells bsegs m 0x61b6e8 [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1] ->
  ro_cells bsegs m GOT_LLVMINIT [C8 (Z_to_bv 64 0)] -> mem_inv bsegs m ->
  evt bsegs (fun ms' => exists (ra' a0' a1' a2' a3' : word) (m' : mem),
      ms' = MS (mkR ra' (Z_to_bv 64 (sp - 80)) gp tp t0 t1 t2 (Z_to_bv 64 plen) (Z_to_bv 64 pp) a0' a1' a2' a3' a4 a5 a6 a7
                    (Z_to_bv 64 L) (Z_to_bv 64 cp) (Z_to_bv 64 TR_LATCH) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (Z_to_bv 64 TR_MAINPATH) fc None m' (seg_rom bsegs)
      /\ munch (trinit_fp sp) m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ tr_frame m' sp ra s0 s1 s2 s3 s4 s5 s6 s7 /\ stk bsegs m' lo (sp - 80)
      /\ rw_cells bsegs m' TR_LATCH [C1 (Z_to_bv 8 1)]
      /\ rw_cells bsegs m' ATX (atexit_cells fin p1 p2 2 BUILTIN 0 E_CALL)
      /\ rw_cells bsegs m' ATX_F1 [C8 (Z_to_bv 64 E_CALL)] /\ rw_cells bsegs m' ATX_A1 [C8 (Z_to_bv 64 E_GUARD)]
      /\ rw_cells bsegs m' 0x61b6e8 [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1])
    (entry_st ra (Z_to_bv 64 sp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 cp) (Z_to_bv 64 L) (Z_to_bv 64 pp) (Z_to_bv 64 plen)
       a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_target_run m).
Proof.
  intros until tm1. intros ST SL LO U16 UT Hcp HL Hpp Hpl HLT HT -> HF HA HK LIBC GI MI.
  unfold entry_st, e_target_run, trinit_fp. unfold TR_LATCH in *. unfold ATX, BUILTIN, E_CALL, atexit_cells in HT.
  unfold ATX_F1 in HF. unfold ATX_A1 in HA. unfold GOT_LLVMINIT in GI. unfold ATX, ATX_F1, ATX_A1, E_CALL, E_GUARD in *.
  pose proof ST as (STa & STb & _). unfold SEGTOP_A in SL.
  pose proof (munch_refl [(sp - 128, sp); (0x5faa90, 0x5faa90 + 1); (0x61b4a8 + 8, 0x61b4a8 + 12); (0x61b4d0, 0x61b4d0 + 8); (0x61b5d0, 0x61b5d0 + 8)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (EU : bv_unsigned (Z_to_bv 64 sp) = sp) by (apply unsigned_lit; lia).
  assert (EL : bv_unsigned (Z_to_bv 64 L) = L) by (apply unsigned_lit; lia).
  assert (EP : bv_unsigned (Z_to_bv 64 plen) = plen) by (apply unsigned_lit; lia).
  carve_frame 80%nat ST.

  xsteps_to 0x84d08%Z.
  destruct k; cbn [atx_latch atx_slot] in HLT, HT.
  -
    clear HK.
    xstep.
    xsteps_to 0x84d54%Z.
    xstep.

    carve_frame 48%nat ST.
    xsteps_to 0xaebf8%Z.
    lazymatch goal with FR2 : rw_cells bsegs _ (sp + -128) _ |- _ => rename FR2 into FRA end.
    xstep.
    release_frame FRA ST (sp + -80).
    xstep.
    xsteps_to 0x84d0c%Z.
    apply evt_done. do 6 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
    split; [eexists; lazymatch goal with FR : rw_cells bsegs _ (sp + -80) _ |- _ => exact FR end|].
    split; [exact ST|].
    repeat (split; [assumption|]). assumption.
  -
    destruct (HK eq_refl) as [-> ->].
    xstep.
    apply evt_done. do 6 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI|].
    split; [eexists; lazymatch goal with FR : rw_cells bsegs _ (sp + -80) _ |- _ => exact FR end|].
    split; [exact ST|].
    repeat (split; [assumption|]). assumption.
Qed.

Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.


Lemma evt_weak_TA : forall (Q Q' : machine_state -> Prop) ms, evt bsegs Q ms -> (forall x, Q x -> Q' x) -> evt bsegs Q' ms.
Proof. intros Q Q' ms H K. eapply evt_mono; [exact H | exact K]. Qed.

Lemma outside_In_TA : forall (W : list (Z * Z)) x lo hi, In (lo, hi) W -> outside W x -> ~ (lo <= x /\ x < hi).
Proof.
  induction W as [|[a b] W IH]; cbn; intros x lo hi Hin Hout; [contradiction|].
  destruct Hout as [Hab Hout].
  destruct Hin as [Heq|Hin].
  - injection Heq as <- <-. exact Hab.
  - exact (IH _ _ _ Hin Hout).
Qed.

Lemma trfp_sub_TA : forall sp, sub_fp (trinit_fp sp) ((sp - 128, sp) :: XENV_FPA).
Proof.
  intros sp x Hx.
  unfold trinit_fp, TR_LATCH, ATX, ATX_F1, ATX_A1.
  unfold XENV_FPA, XREST_FPA in Hx.
  cbn [outside app] in Hx |- *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat split.
  all: try exact I.
  all: intro Hc; destruct Hc as [Hc1 Hc2];
       match goal with H : ~ (_ <= _ /\ _ < _) |- False => apply H; split; lia end.
Qed.

Lemma xrest_out_TA : forall sp lo x, SEGTOP_A <= lo -> lo + 0x1000 <= sp -> in_ranges XREST_FPA x ->
  outside (trinit_fp sp) x.
Proof.
  intros sp lo x HSEG HSP Hr. destruct Hr as [l [h [Hin Hxr]]].
  unfold XREST_FPA in Hin. unfold SEGTOP_A in *.
  unfold trinit_fp, TR_LATCH, ATX, ATX_F1, ATX_A1.
  cbn [outside].
  repeat split.
  all: try exact I.
  all: intro Hc; destruct Hc as [Hc1 Hc2].
  all: repeat (destruct Hin as [E | Hin]; [ injection E as <- <-; lia | ]).
  all: try (simpl in Hin; contradiction).
Qed.

Local Ltac dis_TA := unfold SEGTOP_A in *; unfold disjoint_from, trinit_fp, TR_LATCH, ATX, ATX_F1, ATX_A1, IN_CB;
  cbn [disjoint_from cells_size csize]; rewrite ?Nat2Z.inj_add in *; cbn [Z.of_nat]; repeat split; try exact I; first [left; lia | right; lia].

Lemma trinit_contract_TA : trinit_contract XENVA XENV_FPA.
Proof.
  unfold trinit_contract.
  intros sp lo cp L pp plen ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    Hstk HSEG HLO HMOD HSPB HCP HLB HPP HPL HX Hro Hmi.
  unfold XENVA, XCOREA in HX.
  destruct HX as [[[tid [Htid1 Htid2]] [[fin [p1 [p2 Hap]]] HXR]] HIN].
  pose proof HXR as HXRc. unfold XRESTA in HXRc.
  destruct HXRc as [_ [_ [[cdt [thr [sec [tm1 H5f]]]] _]]].
  unfold atx_ph in Hap. destruct Hap as [k Hk].
  unfold atx_tab in Hk. destruct Hk as [HL' [HA' [[f1 [a1 [HF1 [HA1 Hk2]]]] Hfin]]].
  eapply evt_weak_TA; [ exact (trinit_walk sp lo cp L pp plen ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m k fin p1 p2 f1 a1 cdt thr sec tm1
    Hstk HSEG HLO HMOD HSPB HCP HLB HPP HPL HL' HA' Hfin HF1 HA1 Hk2 H5f Hro Hmi) | ].
  intros ms' (ra' & a0' & a1' & a2' & a3' & m' & -> & Hmu & Hw & Hmi' & Hfr & Hstk' & HL2 & HA2 & HF2 & HG2 & HC28).
  unfold trinit_post.
  exists ra', a0', a1', a2', a3', m'.
  split; [reflexivity|].
  split; [exact (munch_weaken _ _ _ _ (trfp_sub_TA sp) Hmu)|].
  split; [exact Hw|].
  split; [exact Hmi'|].
  split; [exact Hfr|].
  split; [exact Hstk'|].
  unfold XENVA, XCOREA.
  assert (HTID' : rw_cells bsegs m' (TP_A - 168) [C4 (Z_to_bv 64 tid)]).
  { eapply rw_cells_transport; [exact Htid2 | exact Hmu | exact Hw | unfold TP_A; dis_TA]. }
  assert (HXR' : XRESTA m').
  { exact (XREST_locA m m' HXR (fun a Ha => Hmu a (xrest_out_TA sp lo (bv_unsigned a) HSEG HLO Ha))). }
  assert (HIN' : rw_cells bsegs m' IN_CB [C1 (Z_to_bv 8 0)]).
  { eapply rw_cells_transport; [exact HIN | exact Hmu | exact Hw | dis_TA]. }
  assert (HAP' : atx_ph m' fin p1 p2).
  { unfold atx_ph. exists AXP2. unfold atx_tab. cbn [atx_latch atx_slot].
    split; [exact HL2|].
    split; [exact HA2|].
    split; [exists (Z_to_bv 64 E_CALL), (Z_to_bv 64 E_GUARD); split; [exact HF2 | split; [exact HG2 | intros _; split; reflexivity]]|].
    exact Hfin. }
  split.
  - split.
    + exists tid. split; [exact Htid1 | exact HTID'].
    + split; [exists fin, p1, p2; exact HAP' | exact HXR'].
  - exact HIN'.
Qed.

Theorem tr_xenv_okA : tr_xenv XENVA XENV_FPA.
Proof.
  unfold tr_xenv.
  exact (conj trinit_contract_TA (conj XENVA_incb (conj XENVA_resume INCB_fpA))).
Qed.

