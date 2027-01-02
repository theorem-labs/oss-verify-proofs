(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM2UWholeKit — the image-generic helpers of           's RtM2Whole (the Section context and hypotheses,
      carry, the plan cells' carry / transport, the harness's facts between its calls [hb] / [hb_call] / [hb_write],
      rwc_rw, the implM steps), moved to the UBSan frame by         (          ).           (          ,
                   group A2): PORTED to the v6 harness frame, every offset moved, nothing else: 1008 bytes; rt_take's
      out cell at fp + 0; the plan at fp + 8 ([plan_cellsU]); the cursor at fp + 440; the calls' scratch area
      [fp + 456, fp + 912); the saved registers at fp + 912; callees' stack from lo + 48.  RtM2UWhole restates the
      dispatch-specific parts. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzP.GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU
  Core.ZL2W.U_rt_settings_decode Ubsan.ZL2W.UU_rt_plan_chainA Ubsan.ZL2W.UU_rt_plan_chain Ubsan.ZL2W.RtM2UDefs
  Ubsan.ZL2W.RtM2UKit.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageU.rtu_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section Whole.
Context {St ptr Cl : Type}.
Variable e : rt_eff (@M St) ptr.
Variable z : rt_zc (@M St) ptr.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable cstk : rt_callee -> Z.
Hypothesis LAWS : env_laws psegs addr env frame client.
Hypothesis MON : rt_eff_spec_monad e.

Hypothesis L_fdrop : forall c s s' m m' sp X, frame c s s' m m' sp X ->
  (exists s0 m0 O sp0 tp lo, env c s0 m0 O sp0 tp lo /\ Forall (fun iv => lo <= fst iv /\ snd iv <= bv_unsigned sp) X) ->
  frame c s s' m m' sp [].
Hypothesis L_fclient : forall c s s' m m' sp X a n,
  frame c s s' m m' sp X -> client c s sp a n -> (forall x, a <= x < a + n -> outside X x) ->
  agree_on m m' a n /\ client c s' sp a n.
Hypothesis L_cmono : forall c s sp sp' a n,
  client c s sp a n -> bv_unsigned sp' <= bv_unsigned sp -> client c s sp' a n.
Hypothesis BOUND : rt_bound_spec z addr env frame cstk.
Hypothesis MALLOC : rt_malloc_spec e addr env frame cstk.
Hypothesis FREE : rt_free_spec e addr env frame cstk.
Hypothesis COMPRESS2 : rt_compress2_spec z addr env frame client cstk.
Hypothesis UNCOMPRESS2 : rt_uncompress2_spec z addr env frame client cstk.
(** the caller's own frame (between a callee's sp and the caller's entry sp, where env held) is client memory *)
Hypothesis L_cframe : forall c s m O (sp : word) tp lo s' (sp' : word) A n,
  env c s m O sp tp lo -> bv_unsigned sp' <= A -> A + n <= bv_unsigned sp -> client c s' sp' A n.
Hypothesis MEMCMP : rt_memcmp_spec addr env frame cstk.

Lemma implM_bind' : forall {A B} (m : @M St A) (f : A -> @M St B) s Q ms,
  implM psegs m s (fun a s' ms' => implM psegs (f a) s' Q ms') ms -> implM psegs (mbind m f) s Q ms.
Proof. intros A B m f s Q ms H. eapply implM_bind; [exact H| intros a s' ms' H'; exact H']. Qed.

Lemma implM_tt : forall {A} (c : @M St A) s Q ms,
  implM psegs (mbind (mret tt) (fun _ => c)) s Q ms -> implM psegs c s Q ms.
Proof. intros A c s Q ms H. exact H. Qed.



Lemma z8_self : forall b : byte, Z_to_bv 8 (bv_unsigned b) = b.
Proof. intros b. apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range. Qed.

Lemma zbytes_map : forall l : list byte, zbytes (map (fun b => bv_unsigned b) l) = l.
Proof. intros l. unfold zbytes. rewrite map_map. erewrite map_ext; [apply map_id| intros b; apply z8_self]. Qed.

Lemma cells_bytes_c1 : forall l : list byte, cells_bytes (map C1 l) = l.
Proof. induction l as [|b l IH]; cbn; [reflexivity| rewrite IH; reflexivity]. Qed.

Lemma bytes_of_roc : forall m A (l : list byte), ro_cells psegs m A (map C1 l) -> bytes_at psegs m A l.
Proof. intros m A l [_ H]. rewrite cells_bytes_c1 in H. exact H. Qed.


(** ** The harness's facts between its calls, and how they pass a call and a harness write *)

Lemma dj_sub : forall (X : list (Z * Z)) A n A' n', disjoint_from X A n -> A <= A' -> A' + n' <= A + n -> 0 <= n' ->
  disjoint_from X A' n'.
Proof.
  induction X as [|[l h] X IH]; intros A n A' n' D H1 H2 H3; cbn in *; [exact I|].
  destruct D as [D1 D2]. split; [lia| exact (IH A n A' n' D2 H1 H2 H3)].
Qed.

Lemma dj_of_forall : forall (X : list (Z * Z)) A n lo hi, Forall (fun iv => lo <= fst iv /\ snd iv <= hi) X ->
  (A + n <= lo \/ hi <= A) -> disjoint_from X A n.
Proof.
  induction X as [|[l h] X IH]; intros A n lo hi HF HD; cbn; [exact I|].
  inversion HF as [|? ? H1 H2]; subst. cbn in H1. split; [lia| exact (IH A n lo hi H2 HD)].
Qed.

Lemma sub_fp_in : forall (W : list (Z * Z)) lo hi rest,
  Forall (fun iv => lo <= fst iv /\ snd iv <= hi) W -> sub_fp W ((lo, hi) :: rest).
Proof.
  intros W lo hi rest HW x Hx. cbn [outside] in Hx. destruct Hx as [Hx _].
  induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion HW as [|? ? H1 H2]; subst. cbn in H1. split; [lia| exact (IH H2)].
Qed.

Definition hb (c : Cl) (s00 : St) (m00 : mem) (sp0 tp : word) (lo : Z) (pl : rt_plan) (P N : Z) (rest : list byte)
    (sv : list cell) (O : list (ptr * Z)) (s : St) (m : mem) : Prop :=
  env c s m O sp0 tp lo /\ frame c s00 s m00 m sp0 []
  /\ plan_cellsU m (bv_unsigned sp0 - 1008 + 8) pl
  (* UBSan: rt_take left the data pointer in its out cell (fp + 0) and advanced the cursor (fp + 440) to the end *)
  /\ (rw_cells psegs m (bv_unsigned sp0 - 1008) [C8 (wz P)]
      /\ rw_cells psegs m (bv_unsigned sp0 - 1008 + 440) [C8 (wz (P + N)); C8 (wz 0)])
  /\ ro_cells psegs m P (map C1 rest) /\ client c s sp0 P N
  /\ rw_cells psegs m (bv_unsigned sp0 - 1008 + 912) sv
  /\ stk psegs m (bv_unsigned sp0 - 1008) (bv_unsigned sp0).

Lemma carry : forall c s s' m m' (fp : word) X A cs,
  frame c s s' m m' fp X -> rw_cells psegs m A cs -> bv_unsigned fp <= A ->
  disjoint_from X A (Z.of_nat (cells_size cs)) -> rw_cells psegs m' A cs.
Proof using St ptr Cl addr env frame client LAWS.
  intros c s s' m m' fp X A cs F H HA D. apply (rw_cells_agree psegs m m' A cs H).
  intros x Hx. eapply agree_call; [exact LAWS| exact F| lia| eapply disjoint_outside; [exact D| exact Hx]].
Qed.

Lemma plan_cellsU_carry : forall c s s' m m' (fp : word) X F pl,
  frame c s s' m m' fp X -> plan_cellsU m F pl -> bv_unsigned fp <= F -> disjoint_from X F 432 -> plan_cellsU m' F pl.
Proof using St ptr Cl addr env frame client LAWS.
  intros c s s' m m' fp X F pl FR (P1 & P2 & P3 & P4 & P5) HF D.
  split; [|split; [|split; [|split]]].
  - eapply carry; [exact FR| exact P1| lia| unfold settings_cells; cbn [cells_size csize]; eapply dj_sub; [exact D| lia| lia| lia]].
  - eapply carry; [exact FR| exact P2| lia| cbn [cells_size csize]; eapply dj_sub; [exact D| lia| lia| lia]].
  - eapply carry; [exact FR| exact P3| lia| cbn [cells_size csize]; eapply dj_sub; [exact D| lia| lia| lia]].
  - intros k Hk. eapply carry; [exact FR| exact (P4 k Hk)| lia|].
    unfold step_cells; cbn [cells_size csize]; eapply dj_sub; [exact D| lia| lia| lia].
  - intros k Hk. eapply carry; [exact FR| exact (P5 k Hk)| lia|].
    unfold step_cells; cbn [cells_size csize]; eapply dj_sub; [exact D| lia| lia| lia].
Qed.

Lemma plan_cellsU_xport : forall W m m' F pl,
  plan_cellsU m F pl -> munch W m m' -> wmono psegs m m' -> disjoint_from W F 432 -> plan_cellsU m' F pl.
Proof.
  intros W m m' F pl (P1 & P2 & P3 & P4 & P5) MU WM D.
  split; [|split; [|split; [|split]]].
  - eapply rw_cells_transport; [exact P1| exact MU| exact WM| unfold settings_cells; cbn [cells_size csize];
      eapply dj_sub; [exact D| lia| lia| lia]].
  - eapply rw_cells_transport; [exact P2| exact MU| exact WM| cbn [cells_size csize]; eapply dj_sub; [exact D| lia| lia| lia]].
  - eapply rw_cells_transport; [exact P3| exact MU| exact WM| cbn [cells_size csize]; eapply dj_sub; [exact D| lia| lia| lia]].
  - intros k Hk. eapply rw_cells_transport; [exact (P4 k Hk)| exact MU| exact WM|].
    unfold step_cells; cbn [cells_size csize]; eapply dj_sub; [exact D| lia| lia| lia].
  - intros k Hk. eapply rw_cells_transport; [exact (P5 k Hk)| exact MU| exact WM|].
    unfold step_cells; cbn [cells_size csize]; eapply dj_sub; [exact D| lia| lia| lia].
Qed.

(** A call at the frame base whose client writes lie in the frame's scratch area [F + 456, F + 912) (UBSan v6). *)
Lemma hb_call : forall c s00 m00 (sp0 tp : word) lo pl P N rest sv O O' s s' m m' X,
  hb c s00 m00 sp0 tp lo pl P N rest sv O s m ->
  env c s00 m00 [] sp0 tp lo ->
  frame c s s' m m' (wz (bv_unsigned sp0 - 1008)) X -> env c s' m' O' (wz (bv_unsigned sp0 - 1008)) tp lo ->
  0 <= lo -> lo + 48 <= bv_unsigned sp0 - 1008 -> P + N + 8 <= lo -> 0 <= P -> 0 <= N -> length rest = Z.to_nat N ->
  Forall (fun iv => bv_unsigned sp0 - 1008 + 456 <= fst iv /\ snd iv <= bv_unsigned sp0 - 1008 + 912) X ->
  (forall a, bv_unsigned sp0 - 1008 <= a < bv_unsigned sp0 -> ~ outside X a ->
     wview psegs m' (wa a) <> None /\ exists b, mrd psegs m' (wa a) = Some b) ->
  hb c s00 m00 sp0 tp lo pl P N rest sv O' s' m'.
Proof using St ptr Cl addr env frame client LAWS L_fdrop L_fclient.
  intros c s00 m00 sp0 tp lo pl P N rest sv O O' s s' m m' X (E & FR & PC & CU & DA & CL & SV & ST) ENV0 FRM ENV'
    L0 L1 HPN HP HN LEN HX HW.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (HF : bv_unsigned (wz (bv_unsigned sp0 - 1008)) = bv_unsigned sp0 - 1008) by (apply unsigned_lit; lia).
  pose proof LAWS as LW. destruct LW as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L_fmono & _).
  assert (ST' : stk psegs m' (bv_unsigned sp0 - 1008) (bv_unsigned sp0)).
  { rewrite <- HF. eapply stk_call; [exact LAWS| rewrite HF; exact ST| exact FRM| rewrite HF; exact HW]. }
  assert (DX : forall A n, A + n <= bv_unsigned sp0 - 1008 + 456 \/ bv_unsigned sp0 - 1008 + 912 <= A -> disjoint_from X A n).
  { intros A n H. eapply dj_of_forall; [exact HX| exact H]. }
  split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]].
  - eapply ret_env; [exact LAWS| exact ENV'| exact ENV0| rewrite HF; lia| rewrite HF; exact ST'].
  - eapply acc_call; [exact LAWS| exact L_fdrop| exact FR| exact FRM| rewrite HF; lia| exact E|].
    eapply Forall_impl; [| exact HX]. intros [l h]; cbn; lia.
  - eapply plan_cellsU_carry; [exact FRM| exact PC| rewrite HF; lia| apply DX; lia].
  - destruct CU as [CU0 CU1].
    split; (eapply carry; [exact FRM| first [exact CU0| exact CU1]| rewrite HF; lia| cbn [cells_size csize]; apply DX; lia]).
  - pose proof (L_fmono c s s' m m' sp0 _ X X FRM ltac:(rewrite HF; lia) (fun x Hx => Hx)) as FR0.
    destruct (L_fclient c s s' m m' sp0 X P N FR0 CL) as [AG _].
    { intros x Hx. eapply disjoint_outside; [apply (DX P N); lia| exact Hx]. }
    destruct DA as [Hwf Hb]. split; [exact Hwf|]. eapply bytes_at_agree; [exact Hb|].
    rewrite cells_bytes_c1. replace (Z.of_nat (length rest)) with N by lia. exact AG.
  - pose proof (L_fmono c s s' m m' sp0 _ X X FRM ltac:(rewrite HF; lia) (fun x Hx => Hx)) as FR0.
    destruct (L_fclient c s s' m m' sp0 X P N FR0 CL) as [_ CL'].
    { intros x Hx. eapply disjoint_outside; [apply (DX P N); lia| exact Hx]. }
    exact CL'.
  - eapply carry; [exact FRM| exact SV| rewrite HF; lia| apply DX; lia].
  - exact ST'.
Qed.

(** A harness write in its frame's scratch area. *)
Lemma hb_write : forall c s00 m00 (sp0 tp : word) lo pl P N rest sv O s m m' W,
  hb c s00 m00 sp0 tp lo pl P N rest sv O s m ->
  munch W m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  0 <= lo -> lo + 48 <= bv_unsigned sp0 - 1008 -> P + N + 8 <= lo -> 0 <= P -> 0 <= N -> length rest = Z.to_nat N ->
  Forall (fun iv => bv_unsigned sp0 - 1008 + 456 <= fst iv /\ snd iv <= bv_unsigned sp0 - 1008 + 912) W ->
  hb c s00 m00 sp0 tp lo pl P N rest sv O s m'.
Proof using St ptr Cl addr env frame client LAWS.
  intros c s00 m00 sp0 tp lo pl P N rest sv O s m m' W (E & FR & PC & CU & DA & CL & SV & ST) MU WM MI
    L0 L1 HPN HP HN LEN HW.
  assert (DX : forall A n, A + n <= bv_unsigned sp0 - 1008 + 456 \/ bv_unsigned sp0 - 1008 + 912 <= A -> disjoint_from W A n).
  { intros A n H. eapply dj_of_forall; [exact HW| exact H]. }
  assert (SUB : sub_fp W ((lo, bv_unsigned sp0) :: fp_of addr O)).
  { apply sub_fp_in. eapply Forall_impl; [| exact HW]. intros [l h]; cbn; lia. }
  destruct (own_write addr env frame client LAWS c s00 m00 s m m' O sp0 tp lo W E FR MU SUB WM MI) as [E' FR'].
  pose proof LAWS as LW. destruct LW as (_ & L_stk & _).
  split; [exact E'|]. split; [exact FR'|].
  split; [eapply plan_cellsU_xport; [exact PC| exact MU| exact WM| apply DX; lia]|].
  split; [destruct CU as [CU0 CU1];
          split; (eapply rw_cells_transport; [first [exact CU0| exact CU1]| exact MU| exact WM|
                                              cbn [cells_size csize]; apply DX; lia])|].
  split; [eapply ro_cells_transport; [exact DA| exact MU| rewrite cs_c1; apply DX; lia]|].
  split; [exact CL|].
  split; [eapply rw_cells_transport; [exact SV| exact MU| exact WM| apply DX; lia]|].
  pose proof (L_stk _ _ _ _ _ _ _ E') as (S0 & S1 & S2). split; [lia|]. split; [lia|]. intros a Ha. apply S2. lia.
Qed.

(** A written cell run is readable and writable byte by byte. *)
Lemma rwc_rw : forall m A cs, rw_cells psegs m A cs ->
  forall a, A <= a < A + Z.of_nat (cells_size cs) -> wview psegs m (wa a) <> None /\ exists b, mrd psegs m (wa a) = Some b.
Proof.
  intros m A cs [[Hwf (Ha & Hl & Hb)] (Ha' & Hl' & Hw)] a Hrange.
  rewrite cells_bytes_length in Hl, Hb by exact Hwf.
  split.
  - replace a with (A + (a - A)) by lia. apply Hw. lia.
  - specialize (Hb (Z.to_nat (a - A)) ltac:(lia)).
    replace (A + Z.of_nat (Z.to_nat (a - A))) with a in Hb by lia.
    destruct (nth_error (cells_bytes cs) (Z.to_nat (a - A))) as [b|] eqn:E.
    + exists b. exact Hb.
    + exfalso. apply nth_error_None in E. rewrite cells_bytes_length in E by exact Hwf. lia.
Qed.

Lemma bytes_rng : forall l : list byte, Forall (fun x => 0 <= x < 256) (map (fun b => bv_unsigned b) l).
Proof.
  intros l. apply Forall_map. apply Forall_forall. intros b _.
  pose proof (bv_unsigned_in_range 8 b) as H. unfold bv_modulus in H. change (2 ^ Z.of_N 8) with 256 in H. exact H.
Qed.

Lemma nb2z : forall n, 0 <= n -> n + Z.b2z (n =? 0) = (if n =? 0 then 1 else n).
Proof. intros n Hn. destruct (Z.eqb_spec n 0) as [->|NE]; cbn; lia. Qed.

Lemma mod8_of16 : forall a k, a mod 16 = 0 -> (a + 8 * k) mod 8 = 0.
Proof. intros a k H. Z.div_mod_to_equations. lia. Qed.

(** ** The model's effects at the Spec monad, one bind at a time *)

Lemma implM_ebind : forall {A B} (m : @M St A) (f : A -> @M St B) s Q ms,
  implM psegs m s (fun a s' ms' => implM psegs (f a) s' Q ms') ms -> implM psegs (e_bind e m f) s Q ms.
Proof using St ptr e MON. intros A B m f s Q ms H. destruct MON as (EB & _). rewrite (EB _ _ m f). apply implM_bind'. exact H. Qed.

Lemma implM_eret : forall {A} (a : A) s Q ms, evt psegs (Q a s) ms -> implM psegs (e_ret e a) s Q ms.
Proof using St ptr e MON. intros A a s Q ms H. destruct MON as (_ & ER & _). rewrite ER. apply implM_ret. exact H. Qed.

Lemma implM_eabort : forall {A} s (Q : A -> St -> machine_state -> Prop) ms, implM psegs (e_abort e) s Q ms.
Proof using St ptr e MON. intros A s Q ms. destruct MON as (_ & _ & _ & EA). rewrite EA. apply implM_unr. Qed.

Lemma implM_mchk : forall {B} r (k : @M St B) s Q ms,
  (r = 0 -> implM psegs k s Q ms) -> implM psegs (e_bind e (mchk e r RZ_OK RZ_OK RZ_OK) (fun _ => k)) s Q ms.
Proof using St ptr e MON.
  intros B r k s Q ms H. apply implM_ebind. unfold mchk, RZ_OK.
  destruct (Z.eqb_spec r 0) as [->|NE]; cbn [orb].
  - apply implM_eret. apply evt_done. apply H. reflexivity.
  - apply implM_eabort.
Qed.

Lemma implM_xmalloc : forall {B} n (k : ptr -> @M St B) s Q ms,
  implM psegs (e_malloc e (if n =? 0 then 1 else n)) s
    (fun r s' ms' => match r with Some q => implM psegs (k q) s' Q ms' | None => True end) ms ->
  implM psegs (e_bind e (xmalloc e n) k) s Q ms.
Proof using St ptr e MON.
  intros B n k s Q ms H. apply implM_ebind. unfold xmalloc. apply implM_ebind.
  eapply implM_mono; [exact H|]. intros [q|] s' ms' H'.
  - apply implM_eret. apply evt_done. exact H'.
  - apply implM_eabort.
Qed.

(** The one-shot branch: compressBound, malloc, compress2, malloc, uncompress2, memcmp, free, free *)

End Whole.
