(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM2Whole — the whole-file pass (plain 1.3.1 image): from LLVMFuzzerTestOneInput's mode dispatch in whole-file
      mode, RtMProg's [moneshot] under implM, to run_init's call ([m2_whole]): the large-input branch ([m2w_big],
      no one-shot pass) and the one-shot pass ([m2w_small]: compressBound, malloc, compress2, malloc, uncompress2,
      memcmp, free, free), over the callee contracts of RtM2Defs and gzio's frame laws. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImage
  Core.ZL2W.U_rt_settings_decode Core.ZL2W.U_rt_entry_plan Core.ZL2W.U_rt_plan_chain Core.ZL2W.RtM2Defs
  Core.ZL2W.RtM2Kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_rt_entry_mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImage.rt_psegs.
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

(** At run_init's call, as both whole-file paths leave it: the registers run_init and the loop after it read, the
    harness's [env] at its entry stack pointer and the frame it leaves its caller, the plan in the frame, the cursor
    and the data, the saved registers. *)
Definition ri_pre (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (pl : rt_plan) (P N : Z)
    (rest : list byte) (sv : list cell) (s6 s7 s8 s9 s10 s11 : word) (s : St) (ms : machine_state) : Prop :=
  let fp := wz (bv_unsigned sp0 - 992) in
  exists (t0 t1 t2 a2 a3 a4 a5 a6 a7 s2 s5 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (m : mem),
    ms = MS (mkR (wz U_rt_entry_mem.lm_ret_ri) fp gp tp t0 t1 t2 (wz N) (wz P) (wz (bv_unsigned fp + 592)) (wz (bv_unsigned fp + 8))
                 a2 a3 a4 a5 a6 a7 s2 (wz (bv_unsigned fp + 8)) (wz (bv_unsigned fp + 56)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            Fr (wz run_init_entry) fc None m (seg_rom psegs)
    /\ frm0 fc
    /\ env c s m [] sp0 tp lo /\ frame c s00 s m00 m sp0 []
    /\ plan_cells m (bv_unsigned fp + 8) pl
    /\ cur_ok m (bv_unsigned fp) lo P N rest
    /\ client c s sp0 P N
    /\ (exists jk : list byte, rw_cells psegs m (bv_unsigned fp + 456) [CB 456 jk])
    /\ rw_cells psegs m (bv_unsigned fp + 912) sv
    /\ stk psegs m (bv_unsigned fp) (bv_unsigned sp0).

(** the moneshot cap: more than 2^28 bytes, no one-shot pass *)
Lemma moneshot_big : forall pl data, RT_INPUT_CAP < rlen data -> moneshot e z pl data = e_ret e tt.
Proof. intros pl data H. unfold moneshot. rewrite (proj2 (Z.ltb_lt _ _) H). reflexivity. Qed.

(** The large-input branch: the dispatch goes straight to run_init, and the model's moneshot returns. *)
Lemma m2w_big : forall {B : Type} (K : @M St B) (Q : B -> St -> machine_state -> Prop)
    (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (pl : rt_plan) (P N : Z) (rest : list byte)
    (sv : list cell) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (Fr : bvmap 5 word) (fc : bv 32) (m : mem),
  let fp := wz (bv_unsigned sp0 - 992) in
  env c s00 m00 [] sp0 tp lo -> frm0 fc ->
  0 <= lo -> lo + 32 <= bv_unsigned fp -> bv_unsigned fp + 992 = bv_unsigned sp0 ->
  cur_ok m (bv_unsigned fp) lo P N rest -> plan_cells m (bv_unsigned fp + 8) pl -> p_file pl = false ->
  (exists jk : list byte, rw_cells psegs m (bv_unsigned fp + 456) [CB 456 jk]) ->
  rw_cells psegs m (bv_unsigned fp + 912) sv ->
  munch [(bv_unsigned fp - 32, bv_unsigned fp + 992)] m00 m -> wmono psegs m00 m -> mem_inv psegs m ->
  client c s00 sp0 P N ->
  RT_INPUT_CAP < N ->
  (forall s' ms', ri_pre c s00 m00 sp0 gp tp lo pl P N rest sv s6 s7 s8 s9 s10 s11 s' ms' ->
     implM psegs K s' Q ms') ->
  implM psegs (e_bind e (moneshot e z pl (map (fun b => bv_unsigned b) rest)) (fun _ => K)) s00 Q
    (MS (mkR (wz lf_ret_i2) fp gp tp t0 t1 t2 (wz N) (wz (bv_unsigned fp + 456)) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (bv_unsigned fp + 456)) (wz lf_itab) (wz (bv_unsigned fp + 56)) (wz 205)
             s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        Fr (wz lf_dispatch) fc None m (seg_rom psegs)).
Proof.
  intros B K Q c s00 m00 sp0 gp tp lo pl P N rest sv t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    Fr fc m fp ENV0 FRM L0 L1 L2 (CUR & DAT & LEN & HP & HN & HPN) PLC PF JK SV MU WM MI CLI BIG KH.
  destruct MON as (EB & ER & _ & _).
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (LD : rlen (map (fun b => bv_unsigned b) rest) = N) by (unfold rlen; rewrite length_map; lia).
  rewrite moneshot_big by lia. rewrite EB, ER.
  (* the file_mode cell, 0 *)
  destruct PLC as (PSET & PFM & PNI & PD & PI).
  rewrite PF in PFM. cbn [Z.b2z] in PFM.
  change [C4 (wz 0); C4 (wz (Z.b2z (p_finlast pl))); C4 (wz (Z.of_nat (p_nd pl)))]
    with ([C4 (wz 0)] ++ [C4 (wz (Z.b2z (p_finlast pl))); C4 (wz (Z.of_nat (p_nd pl)))]) in PFM.
  apply rwc_app in PFM. destruct PFM as [PFM0 PFM1].
  assert (PFM0' : rw_cells psegs m (bv_unsigned fp + 36) [C4 (wz 0)]) by (eapply rwc_eq; [exact PFM0| lia]).
  pose proof lf_dwb_proof as DWB. unfold lf_dwb_stmt in DWB.
  apply implM_evt with (P := fun ms' => ri_pre c s00 m00 sp0 gp tp lo pl P N rest sv s6 s7 s8 s9 s10 s11 s00 ms');
    [| intros ms' H; exact (KH s00 ms' H)].
  eapply evt_mono.
  { apply (DWB (wz lf_ret_i2) fp gp tp t0 t1 t2 (wz (bv_unsigned fp + 456)) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (bv_unsigned fp + 456)) (wz lf_itab) (wz (bv_unsigned fp + 56)) (wz 205) s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 Fr fc m P N); first [exact (proj1 CUR)| exact (proj1 PFM0')| (unfold RT_INPUT_CAP in BIG; lia)]. }
  intros ms' ->.
  destruct LAWS as (L_mi & L_stk & _ & _ & L_own & _ & _ & _ & L_frefl & L_ftr & _).
  assert (SUB : sub_fp [(bv_unsigned fp - 32, bv_unsigned fp + 992)] [(lo, bv_unsigned sp0)]).
  { intros x Hx. cbn [outside] in *. split; [lia| exact I]. }
  destruct (L_own c s00 m00 m [] sp0 tp lo ENV0 ltac:(eapply munch_weaken; [exact SUB| exact MU]) WM MI) as [ENV1 FR1].
  exists t0, t1, t2, a2, a3, a4, a5, a6, a7, (wz (bv_unsigned fp + 456)), (wz 205),
    t3, t4, t5, t6, Fr, fc, m.
  split; [reflexivity|].
  split; [exact FRM|]. split; [exact ENV1|]. split; [exact FR1|].
  split; [split; [exact PSET| split; [rewrite PF; exact (rwc_join _ _ _ _ _ PFM0 PFM1 ltac:(cbn; lia))| split; [assumption| split; assumption]]]|].
  split; [split; [exact CUR| split; [exact DAT| split; [exact LEN| split; [exact HP| split; [exact HN| exact HPN]]]]]|].
  split; [exact CLI|]. split; [exact JK|]. split; [exact SV|].
  fold fp. pose proof (L_stk _ _ _ _ _ _ _ ENV1) as (S0 & S1 & S2). split; [lia|]. split; [lia|]. intros a Ha. apply S2. lia.
Qed.

(** ** The one-shot pass (at most 2^28 bytes) *)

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

(** r5 (uncompress2's four facts): a kept block stays writable *)
Lemma wr_at_keeps_w : forall K (m m' : mem) a n lo hi, keeps psegs K m m' -> In (lo, hi) K -> lo <= a ->
  a + n <= hi -> wr_at psegs m a n -> wr_at psegs m' a n.
Proof.
  intros K m m' a n lo hi HK Hin H1 H2 (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|].
  intros i Hi. destruct (HK (wa (a + i))) as [_ HW]; [| apply HW; apply W2; exact Hi].
  rewrite wa_unsigned by lia. clear - Hin H1 H2 Hi. induction K as [|[l h] K IH]; [contradiction|].
  cbn [outside]. intros [Hn Ho]. destruct Hin as [E|Hin]; [injection E as -> ->; apply Hn; lia| exact (IH Hin Ho)].
Qed.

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
  /\ plan_cells m (bv_unsigned sp0 - 992 + 8) pl
  /\ rw_cells psegs m (bv_unsigned sp0 - 992 + 440) [C8 (wz P); C8 (wz N)]
  /\ ro_cells psegs m P (map C1 rest) /\ client c s sp0 P N
  /\ rw_cells psegs m (bv_unsigned sp0 - 992 + 912) sv
  /\ stk psegs m (bv_unsigned sp0 - 992) (bv_unsigned sp0).

Lemma carry : forall c s s' m m' (fp : word) X A cs,
  frame c s s' m m' fp X -> rw_cells psegs m A cs -> bv_unsigned fp <= A ->
  disjoint_from X A (Z.of_nat (cells_size cs)) -> rw_cells psegs m' A cs.
Proof using St ptr Cl addr env frame client LAWS.
  intros c s s' m m' fp X A cs F H HA D. apply (rw_cells_agree psegs m m' A cs H).
  intros x Hx. eapply agree_call; [exact LAWS| exact F| lia| eapply disjoint_outside; [exact D| exact Hx]].
Qed.

Lemma plan_cells_carry : forall c s s' m m' (fp : word) X F pl,
  frame c s s' m m' fp X -> plan_cells m F pl -> bv_unsigned fp <= F -> disjoint_from X F 432 -> plan_cells m' F pl.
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

Lemma plan_cells_xport : forall W m m' F pl,
  plan_cells m F pl -> munch W m m' -> wmono psegs m m' -> disjoint_from W F 432 -> plan_cells m' F pl.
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

(** A call at the frame base whose client writes lie in the frame's scratch area [F + 448, F + 784). *)
Lemma hb_call : forall c s00 m00 (sp0 tp : word) lo pl P N rest sv O O' s s' m m' X,
  hb c s00 m00 sp0 tp lo pl P N rest sv O s m ->
  env c s00 m00 [] sp0 tp lo ->
  frame c s s' m m' (wz (bv_unsigned sp0 - 992)) X -> env c s' m' O' (wz (bv_unsigned sp0 - 992)) tp lo ->
  0 <= lo -> lo + 32 <= bv_unsigned sp0 - 992 -> P + N + 8 <= lo -> 0 <= P -> 0 <= N -> length rest = Z.to_nat N ->
  Forall (fun iv => bv_unsigned sp0 - 992 + 456 <= fst iv /\ snd iv <= bv_unsigned sp0 - 992 + 912) X ->
  (forall a, bv_unsigned sp0 - 992 <= a < bv_unsigned sp0 -> ~ outside X a ->
     wview psegs m' (wa a) <> None /\ exists b, mrd psegs m' (wa a) = Some b) ->
  hb c s00 m00 sp0 tp lo pl P N rest sv O' s' m'.
Proof using St ptr Cl addr env frame client LAWS L_fdrop L_fclient.
  intros c s00 m00 sp0 tp lo pl P N rest sv O O' s s' m m' X (E & FR & PC & CU & DA & CL & SV & ST) ENV0 FRM ENV'
    L0 L1 HPN HP HN LEN HX HW.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (HF : bv_unsigned (wz (bv_unsigned sp0 - 992)) = bv_unsigned sp0 - 992) by (apply unsigned_lit; lia).
  pose proof LAWS as LW. destruct LW as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L_fmono & _).
  assert (ST' : stk psegs m' (bv_unsigned sp0 - 992) (bv_unsigned sp0)).
  { rewrite <- HF. eapply stk_call; [exact LAWS| rewrite HF; exact ST| exact FRM| rewrite HF; exact HW]. }
  assert (DX : forall A n, A + n <= bv_unsigned sp0 - 992 + 456 \/ bv_unsigned sp0 - 992 + 912 <= A -> disjoint_from X A n).
  { intros A n H. eapply dj_of_forall; [exact HX| exact H]. }
  split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]].
  - eapply ret_env; [exact LAWS| exact ENV'| exact ENV0| rewrite HF; lia| rewrite HF; exact ST'].
  - eapply acc_call; [exact LAWS| exact L_fdrop| exact FR| exact FRM| rewrite HF; lia| exact E|].
    eapply Forall_impl; [| exact HX]. intros [l h]; cbn; lia.
  - eapply plan_cells_carry; [exact FRM| exact PC| rewrite HF; lia| apply DX; lia].
  - eapply carry; [exact FRM| exact CU| rewrite HF; lia| cbn [cells_size csize]; apply DX; lia].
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
  0 <= lo -> lo + 32 <= bv_unsigned sp0 - 992 -> P + N + 8 <= lo -> 0 <= P -> 0 <= N -> length rest = Z.to_nat N ->
  Forall (fun iv => bv_unsigned sp0 - 992 + 456 <= fst iv /\ snd iv <= bv_unsigned sp0 - 992 + 912) W ->
  hb c s00 m00 sp0 tp lo pl P N rest sv O s m'.
Proof using St ptr Cl addr env frame client LAWS.
  intros c s00 m00 sp0 tp lo pl P N rest sv O s m m' W (E & FR & PC & CU & DA & CL & SV & ST) MU WM MI
    L0 L1 HPN HP HN LEN HW.
  assert (DX : forall A n, A + n <= bv_unsigned sp0 - 992 + 456 \/ bv_unsigned sp0 - 992 + 912 <= A -> disjoint_from W A n).
  { intros A n H. eapply dj_of_forall; [exact HW| exact H]. }
  assert (SUB : sub_fp W ((lo, bv_unsigned sp0) :: fp_of addr O)).
  { apply sub_fp_in. eapply Forall_impl; [| exact HW]. intros [l h]; cbn; lia. }
  destruct (own_write addr env frame client LAWS c s00 m00 s m m' O sp0 tp lo W E FR MU SUB WM MI) as [E' FR'].
  pose proof LAWS as LW. destruct LW as (_ & L_stk & _).
  split; [exact E'|]. split; [exact FR'|].
  split; [eapply plan_cells_xport; [exact PC| exact MU| exact WM| apply DX; lia]|].
  split; [eapply rw_cells_transport; [exact CU| exact MU| exact WM| cbn [cells_size csize]; apply DX; lia]|].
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
Lemma m2w_small : forall (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (pl : rt_plan) (P N : Z)
    (rest : list byte) (sv : list cell) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (Fr : bvmap 5 word) (fc : bv 32) (m : mem),
  let fp := wz (bv_unsigned sp0 - 992) in
  env c s00 m00 [] sp0 tp lo -> frm0 fc -> bv_unsigned sp0 mod 16 = 0 ->
  0 <= lo -> lo + 32 <= bv_unsigned fp -> bv_unsigned fp + 992 = bv_unsigned sp0 ->
  (forall k, 0 <= cstk k /\ lo + cstk k <= bv_unsigned fp) ->
  cur_ok m (bv_unsigned fp) lo P N rest -> plan_cells m (bv_unsigned fp + 8) pl -> p_file pl = false ->
  -1 <= s_level (p_set pl) <= 9 ->
  (exists jk : list byte, rw_cells psegs m (bv_unsigned fp + 456) [CB 456 jk]) ->
  rw_cells psegs m (bv_unsigned fp + 912) sv ->
  munch [(bv_unsigned fp - 32, bv_unsigned fp + 992)] m00 m -> wmono psegs m00 m -> mem_inv psegs m ->
  client c s00 sp0 P N ->
  N <= RT_INPUT_CAP ->
  implM psegs (moneshot e z pl (map (fun b => bv_unsigned b) rest)) s00
    (fun _ s' ms' => evt psegs (ri_pre c s00 m00 sp0 gp tp lo pl P N rest sv s6 s7 s8 s9 s10 s11 s') ms')
    (MS (mkR (wz lf_ret_i2) fp gp tp t0 t1 t2 (wz N) (wz (bv_unsigned fp + 456)) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (bv_unsigned fp + 456)) (wz lf_itab) (wz (bv_unsigned fp + 56)) (wz 205)
             s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        Fr (wz lf_dispatch) fc None m (seg_rom psegs)).
Proof.
  intros c s00 m00 sp0 gp tp lo pl P N rest sv t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    Fr fc m fp ENV0 FRM AL L0 L1 L2 CS (CUR & DAT & LEN & HP & HN & HPN) PLC PF LVR JK SV MU WM MI CLI SMALL.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (HFP : bv_unsigned fp = bv_unsigned sp0 - 992) by lia.
  assert (FAL : bv_unsigned fp mod 16 = 0) by (Z.div_mod_to_equations; lia).
  assert (LD : rlen (map (fun b => bv_unsigned b) rest) = N) by (unfold rlen; rewrite length_map; lia).
  pose proof LAWS as LW.
  destruct LW as (L_mi & L_stk & _ & _ & L_own & L_push & L_pop & _ & L_frefl & L_ftr & L_fmono & L_above & _).
  (* the harness's facts at the dispatch *)
  assert (SUB : sub_fp [(bv_unsigned fp - 32, bv_unsigned fp + 992)] [(lo, bv_unsigned sp0)]).
  { intros x Hx. cbn [outside] in *. split; [lia| exact I]. }
  destruct (L_own c s00 m00 m [] sp0 tp lo ENV0 ltac:(eapply munch_weaken; [exact SUB| exact MU]) WM MI) as [ENV1 FR1].
  assert (HB0 : hb c s00 m00 sp0 tp lo pl P N rest sv [] s00 m).
  { pose proof (L_stk _ _ _ _ _ _ _ ENV1) as (S0 & S1 & S2).
    unfold hb. rewrite <- HFP. split; [exact ENV1|]. split; [exact FR1|]. split; [exact PLC|]. split; [exact CUR|].
    split; [exact DAT|]. split; [exact CLI|]. split; [exact SV|].
    split; [lia|]. split; [lia|]. intros a Ha. apply S2. lia. }
  (* the file_mode cell *)
  pose proof PLC as (PSET & PFM & PNI & PD & PI).
  rewrite PF in PFM. cbn [Z.b2z] in PFM.
  change [C4 (wz 0); C4 (wz (Z.b2z (p_finlast pl))); C4 (wz (Z.of_nat (p_nd pl)))]
    with ([C4 (wz 0)] ++ [C4 (wz (Z.b2z (p_finlast pl))); C4 (wz (Z.of_nat (p_nd pl)))]) in PFM.
  apply rwc_app in PFM. destruct PFM as [PFM0 PFM1].
  assert (PFM0' : rw_cells psegs m (bv_unsigned fp + 36) [C4 (wz 0)]) by (eapply rwc_eq; [exact PFM0| lia]).
  (* the model: the cap test fails; bound := compressBound n *)
  unfold moneshot. rewrite LD. rewrite (proj2 (Z.ltb_ge _ _) SMALL). cbv beta iota zeta.
  (* Dw: the dispatch to compressBound's call *)
  pose proof lf_dw_proof as DW. unfold lf_dw_stmt in DW.
  eapply implM_evt.
  { apply (DW (wz lf_ret_i2) fp gp tp t0 t1 t2 (wz (bv_unsigned fp + 456)) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (bv_unsigned fp + 456)) (wz lf_itab) (wz (bv_unsigned fp + 56)) (wz 205) s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 Fr fc m P N); first [exact (proj1 CUR)| exact (proj1 PFM0')| (unfold RT_INPUT_CAP in SMALL; lia)]. }
  intros ms1 ->.
  (* compressBound: a leaf with no effect *)
  apply implM_tt. apply implM_bind'. eapply implM_mono.
  { apply (BOUND [] N ltac:(unfold RT_INPUT_CAP in SMALL; lia)); [| | | | ].
    - eapply call_env; [exact LAWS| exact ENV1| lia].
    - reflexivity.
    - pose proof (CS RCBound). lia.
    - exact FAL.
    - exact FRM. }
  intros [] s1 ms2 POST.
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV2 & FRAME2 & KEEP2 & RB & RBR & RB30).
  assert (HB1 : hb c s00 m00 sp0 tp lo pl P N rest sv [] s1 m1).
  { eapply hb_call; [exact HB0| exact ENV0| exact FRAME2| exact ENV2| lia| lia| lia| lia| lia| exact LEN| constructor|].
    intros a Ha Hn. exfalso. apply Hn. exact I. }
  set (B := zc_bound z N) in *. subst a0b.
  rewrite ret_pc_even by (unfold lf_ret_cb; first [lia| reflexivity]).
  (* W1: on to malloc(B) *)
  pose proof U_rt_entry_mem.lm_w1_proof as W1. unfold U_rt_entry_mem.lm_w1_stmt in W1.
  eapply implM_evt.
  { apply (W1 (wz lf_ret_cb) fp gp tp t0b t1b t2b a1b a2b a3b a4b a5b a6b a7b
             (wz (bv_unsigned fp + 456)) (wz lf_itab) (wz (bv_unsigned fp + 56)) (wz 205) s6 s7 s8 s9 s10 s11
             t3b t4b t5b t6b Fb fcb m1 N P B); lia. }
  intros ms3 ->.
  replace (B + Z.b2z (B =? 0)) with B by (rewrite (proj2 (Z.eqb_neq B 0)) by lia; cbn; lia).
  apply implM_xmalloc. rewrite (proj2 (Z.eqb_neq B 0)) by lia.
  eapply implM_mono.
  { apply (MALLOC [] B ltac:(lia)); [| | | | ].
    - eapply call_env; [exact LAWS| exact (proj1 HB1)| lia].
    - reflexivity.
    - pose proof (CS RCMalloc). lia.
    - exact FAL.
    - exact FRM1. }
  intros [p|] s2 ms4 POST; [| exact I].
  destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                    & m2 & -> & FRM2 & ENV3 & FRAME3 & KEEP3 & (RA0 & RAP & RAB & RWR & RBS & RDJ)).
  subst a0c.
  assert (HB2 : hb c s00 m00 sp0 tp lo pl P N rest sv [(p, B)] s2 m2).
  { eapply hb_call; [exact HB1| exact ENV0| exact FRAME3| exact ENV3| lia| lia| lia| lia| lia| exact LEN| constructor|].
    intros a Ha Hn. exfalso. apply Hn. exact I. }
  (* the scratch area at fp + 456, carried over both calls, cut into its cells *)
  destruct JK as [jk JK0].
  assert (JK2 : rw_cells psegs m2 (bv_unsigned fp + 456) [CB 456 jk]).
  { eapply carry; [exact FRAME3| eapply carry; [exact FRAME2| exact JK0| lia| exact I]| lia| exact I]. }
  destruct (rwc_w8 m2 (bv_unsigned fp + 456) 456 jk 128 JK2 ltac:(lia)) as [x448 X448].
  destruct (rwc_w8 m2 (bv_unsigned fp + 456) 456 jk 0 JK2 ltac:(lia)) as [x456 X456].
  destruct (rwc_w8 m2 (bv_unsigned fp + 456) 456 jk 136 JK2 ltac:(lia)) as [x464 X464].
  pose proof (rwc_cut m2 (bv_unsigned fp + 456) 456 jk 144 312 JK2 ltac:(lia)) as JKR.
  pose proof (rwc_cut m2 (bv_unsigned fp + 456) 456 jk 8 120 JK2 ltac:(lia)) as JKS.
  assert (X464' : rw_cells psegs m2 (bv_unsigned fp + 592) [C8 x464]) by (eapply rwc_eq; [exact X464| lia]).
  rewrite ret_pc_even by (unfold U_rt_entry_mem.lm_ret_m1; first [lia| reflexivity]).
  (* W2: destLen := B, on to compress2 *)
  pose proof (proj1 (proj2 (proj2 HB2))) as PC2. destruct PC2 as (SET2 & _).
  unfold settings_cells in SET2.
  change [C4 (wz (s_level (p_set pl))); C4 (wz (s_strategy (p_set pl))); C4 (wz (s_format (p_set pl)));
          C4 (wz (s_window (p_set pl))); C4 (wz (s_wbits (p_set pl))); C4 (wz (s_mem (p_set pl)));
          C4 (wz (s_iwbits (p_set pl)))]
    with ([C4 (wz (s_level (p_set pl)))] ++ [C4 (wz (s_strategy (p_set pl))); C4 (wz (s_format (p_set pl)));
          C4 (wz (s_window (p_set pl))); C4 (wz (s_wbits (p_set pl))); C4 (wz (s_mem (p_set pl)));
          C4 (wz (s_iwbits (p_set pl)))]) in SET2.
  apply rwc_app in SET2. destruct SET2 as [LVC _].
  assert (LVC' : ro_cells psegs m2 (bv_unsigned fp + 8) [C4 (wz (s_level (p_set pl)))])
    by (rewrite HFP; exact (proj1 LVC)).
  pose proof (L_mi _ _ _ _ _ _ _ ENV3) as MI2.
  pose proof U_rt_entry_mem.lm_w2_proof as W2. unfold U_rt_entry_mem.lm_w2_stmt in W2.
  eapply implM_evt.
  { apply (W2 (wz U_rt_entry_mem.lm_ret_m1) fp gp tp t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c (wz (bv_unsigned fp + 456))
             (wz (bv_unsigned fp + 56)) (wz 205) s6 s7 s8 s9 s10 s11 t3c t4c t5c t6c x464 Fc fcc m2 N P B (addr p)
             (s_level (p_set pl))); first [exact LVC'| exact X464'| exact MI2| lia]. }
  intros ms5 (m3 & -> & DL3 & MU3 & WM3 & MI3).
  assert (HB3 : hb c s00 m00 sp0 tp lo pl P N rest sv [(p, B)] s2 m3).
  { eapply hb_write; [exact HB2| exact MU3| exact WM3| exact MI3| lia| lia| lia| lia| lia| exact LEN|].
    constructor; [cbn; lia| constructor]. }
  (* the destination block as malloc left it: W2 wrote only destLen's cell, which lies above lo (RtM2Defs r3) *)
  assert (DWR3 : wr_at psegs m3 (addr p) B) by (eapply wr_at_transport; [exact RWR| exact WM3]).
  assert (DBS3 : exists bs : list byte, Z.of_nat (length bs) = B /\ bytes_at psegs m3 (addr p) bs).
  { destruct RBS as (dbs & DBL & DBS). exists dbs. split; [exact DBL|].
    eapply bytes_at_transport; [exact DBS| exact MU3|].
    pose proof LAWS as LW3. destruct LW3 as (_ & _ & L_ssep3 & _).
    pose proof (proj1 (Forall_forall _ _) (L_ssep3 _ _ _ _ _ _ _ (proj1 HB2)) (addr p, addr p + B)
                  ltac:(unfold fp_of; cbn [map fst snd]; left; reflexivity)) as SS1.
    cbn [fst snd] in SS1. rewrite DBL. cbn [disjoint_from]. split; [lia| exact I]. }
  (* compress2 *)
  apply implM_ebind. eapply implM_mono.
  { apply (COMPRESS2 [] [] p B (bv_unsigned fp + 592) P (s_level (p_set pl)) (map (fun b => bv_unsigned b) rest));
      [| | | | ].
    - eapply call_env; [exact LAWS| exact (proj1 HB3)| lia].
    - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [rewrite length_map; f_equal; lia|]. split; [reflexivity|].
      split; [exact DL3|]. split; [lia|].
      split; [replace (bv_unsigned fp + 592) with (bv_unsigned fp + 8 * 74) by lia; exact (mod8_of16 _ _ FAL)|].
      split; [eapply L_cframe; [exact ENV0| lia| lia]|].
      split; [rewrite zbytes_map; apply bytes_of_roc; exact (proj1 (proj2 (proj2 (proj2 (proj2 HB3)))))|].
      split; [apply bytes_rng|].
      split; [replace (Z.of_nat (length (map (fun b => bv_unsigned b) rest))) with N by (rewrite length_map; lia);
              split; [eapply L_cmono; [exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 HB3))))))| lia]|
                      pose proof (CS RCCompress2); lia]|].
      split; [lia|]. split; [lia|]. split; [rewrite length_map; unfold RT_INPUT_CAP in SMALL; lia|].
      split; [rewrite length_map; replace (Z.of_nat (length rest)) with N by lia; reflexivity|].
      split; [exact DWR3| exact DBS3].
    - pose proof (CS RCCompress2). lia.
    - exact FAL.
    - exact FRM2. }
  intros [cret cb] s3 ms6 POST.
  destruct POST as (t0d & t1d & t2d & a0d & a1d & a2d & a3d & a4d & a5d & a6d & a7d & t3d & t4d & t5d & t6d & Fd & fcd
                    & m4 & -> & FRM3 & ENV4 & FRAME4 & KEEP4 & (RC0 & RCOK & PWR4 & PBS4)).
  cbv beta iota. apply implM_mchk. intros HC. subst cret. subst a0d.
  destruct (RCOK eq_refl) as (CBB & CBF & CBL & DL4).
  assert (HB4 : hb c s00 m00 sp0 tp lo pl P N rest sv [(p, B)] s3 m4).
  { eapply hb_call; [exact HB3| exact ENV0| exact FRAME4| exact ENV4| lia| lia| lia| lia| lia| exact LEN| |].
    - constructor; [cbn; lia| constructor].
    - intros a Ha Hn.
      assert (Hr : bv_unsigned fp + 592 <= a < bv_unsigned fp + 592 + 8).
      { destruct (Z_lt_le_dec a (bv_unsigned fp + 592)); destruct (Z_lt_le_dec a (bv_unsigned fp + 592 + 8));
          try lia; (exfalso; apply Hn; cbn [outside]; split; [lia| exact I]). }
      apply (rwc_rw m4 (bv_unsigned fp + 592) _ DL4). cbn [cells_size csize]. lia. }
  (* the scratch cells and the compressed block, carried to m4 *)
  assert (X448' : rw_cells psegs m4 (bv_unsigned fp + 584) [C8 x448]).
  { eapply carry; [exact FRAME4| eapply rw_cells_transport; [eapply rwc_eq; [exact X448| lia]| exact MU3| exact WM3|
      (cbn; repeat split; lia)]| lia| (cbn; repeat split; lia)]. }
  assert (X456' : rw_cells psegs m4 (bv_unsigned fp + 456) [C8 x456]).
  { eapply carry; [exact FRAME4| eapply rw_cells_transport; [eapply rwc_eq; [exact X456| lia]| exact MU3| exact WM3|
      (cbn; repeat split; lia)]| lia| (cbn; repeat split; lia)]. }
  assert (JKR' : rw_cells psegs m4 (bv_unsigned fp + 600) [CB 312 (firstn 312 (skipn 144 jk))]).
  { eapply carry; [exact FRAME4| eapply rw_cells_transport; [eapply rwc_eq; [exact JKR| lia]| exact MU3| exact WM3|
      (cbn; repeat split; lia)]| lia| (cbn; repeat split; lia)]. }
  assert (JKS' : rw_cells psegs m4 (bv_unsigned fp + 464) [CB 120 (firstn 120 (skipn 8 jk))]).
  { eapply carry; [exact FRAME4| eapply rw_cells_transport; [eapply rwc_eq; [exact JKS| lia]| exact MU3| exact WM3|
      (cbn; repeat split; lia)]| lia| (cbn; repeat split; lia)]. }
  rewrite ret_pc_even by (unfold U_rt_entry_mem.lm_ret_c2; first [lia| reflexivity]).
  (* W3: on to malloc(n ? n : 1) *)
  pose proof U_rt_entry_mem.lm_w3_proof as W3. unfold U_rt_entry_mem.lm_w3_stmt in W3.
  eapply implM_evt.
  { apply (W3 (wz U_rt_entry_mem.lm_ret_c2) fp gp tp t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d (wz (addr p)) (wz B)
             (wz (bv_unsigned fp + 56)) (wz 205) s6 s7 s8 s9 s10 s11 t3d t4d t5d t6d Fd fcd m4 N P); unfold RT_INPUT_CAP in SMALL; lia. }
  intros ms7 ->.
  rewrite (nb2z N HN).
  apply implM_xmalloc.
  set (n' := if N =? 0 then 1 else N) in *.
  assert (Hn' : 0 < n' < 2 ^ 32) by (unfold n'; destruct (Z.eqb_spec N 0); unfold RT_INPUT_CAP in SMALL; lia).
  eapply implM_mono.
  { apply (MALLOC [(p, B)] n' ltac:(lia)); [| | | | ].
    - eapply call_env; [exact LAWS| exact (proj1 HB4)| lia].
    - reflexivity.
    - pose proof (CS RCMalloc). lia.
    - exact FAL.
    - exact FRM3. }
  intros [q|] s4 ms8 POST; [| exact I].
  destruct POST as (t0e & t1e & t2e & a0e & a1e & a2e & a3e & a4e & a5e & a6e & a7e & t3e & t4e & t5e & t6e & Fe & fce
                    & m5 & -> & FRM4 & ENV5 & FRAME5 & KEEP5 & (RQ0 & RQP & RQB & RQW & RQS & RQD)).
  subst a0e.
  assert (HB5 : hb c s00 m00 sp0 tp lo pl P N rest sv [(q, n'); (p, B)] s4 m5).
  { eapply hb_call; [exact HB4| exact ENV0| exact FRAME5| exact ENV5| lia| lia| lia| lia| lia| exact LEN| constructor|].
    intros a Ha Hn. exfalso. apply Hn. exact I. }
  assert (C448 : rw_cells psegs m5 (bv_unsigned fp + 456)
                  [C8 x456; CB 120 (firstn 120 (skipn 8 jk)); C8 x448; C8 (wz (Z.of_nat (length cb)))]).
  { change [C8 x456; CB 120 (firstn 120 (skipn 8 jk)); C8 x448; C8 (wz (Z.of_nat (length cb)))]
      with ([C8 x456] ++ [CB 120 (firstn 120 (skipn 8 jk))] ++ [C8 x448] ++ [C8 (wz (Z.of_nat (length cb)))]).
    apply (rwc_join _ _ (bv_unsigned fp + 464)); [eapply carry; [exact FRAME5| exact X456'| lia| exact I]| |cbn; lia].
    apply (rwc_join _ _ (bv_unsigned fp + 584)); [eapply carry; [exact FRAME5| exact JKS'| lia| exact I]| |cbn; lia].
    apply (rwc_join _ _ (bv_unsigned fp + 592)); [eapply carry; [exact FRAME5| exact X448'| lia| exact I]| |cbn; lia].
    eapply carry; [exact FRAME5| exact DL4| lia| exact I]. }
  assert (JKR5 : rw_cells psegs m5 (bv_unsigned fp + 600) [CB 312 (firstn 312 (skipn 144 jk))])
    by (eapply carry; [exact FRAME5| exact JKR'| lia| exact I]).
  (* the compressed block, kept by malloc *)
  assert (CBB5 : bytes_at psegs m5 (addr p) (zbytes cb)).
  { eapply bytes_at_agree; [exact CBB|]. eapply keeps_agree_iv; [exact KEEP5| left; reflexivity| cbn; lia|].
    cbn [fst snd]. unfold zbytes. rewrite length_map. lia. }
  (* r5: the compressed block, whole, stays writable and holds bytes (compress2's post, then malloc keeps it) *)
  assert (PWR5 : wr_at psegs m5 (addr p) B).
  { apply (wr_at_keeps_w _ m4 m5 _ _ (addr p) (addr p + B) KEEP5); [left; reflexivity| lia| lia| exact PWR4]. }
  assert (PBS5 : exists bs : list byte, Z.of_nat (length bs) = B /\ bytes_at psegs m5 (addr p) bs).
  { destruct PBS4 as (pbs & PBL & PBS). exists pbs. split; [exact PBL|].
    eapply bytes_at_agree; [exact PBS|]. eapply keeps_agree_iv; [exact KEEP5| left; reflexivity| cbn; lia|].
    cbn [fst snd]. lia. }
  rewrite ret_pc_even by (unfold U_rt_entry_mem.lm_ret_m2; first [lia| reflexivity]).
  (* W4: the lengths, on to uncompress2 *)
  pose proof (L_mi _ _ _ _ _ _ _ ENV5) as MI5.
  pose proof U_rt_entry_mem.lm_w4_proof as W4. unfold U_rt_entry_mem.lm_w4_stmt in W4.
  eapply implM_evt.
  { apply (W4 (wz U_rt_entry_mem.lm_ret_m2) fp gp tp t0e t1e t2e a1e a2e a3e a4e a5e a6e a7e (wz B)
             (wz (bv_unsigned fp + 56)) (wz 205) s6 s7 s8 s9 s10 s11 t3e t4e t5e t6e x448 x456 Fe fce m5 N P (addr p)
             (addr q) (Z.of_nat (length cb)) (firstn 120 (skipn 8 jk))); first [exact C448| exact MI5| (unfold RT_INPUT_CAP in SMALL; lia)]. }
  intros ms9 (m6 & -> & C448' & MU6 & WM6 & MI6).
  assert (HB6 : hb c s00 m00 sp0 tp lo pl P N rest sv [(q, n'); (p, B)] s4 m6).
  { eapply hb_write; [exact HB5| exact MU6| exact WM6| exact MI6| lia| lia| lia| lia| lia| exact LEN|].
    constructor; [cbn; lia| constructor]. }
  assert (JKR6 : rw_cells psegs m6 (bv_unsigned fp + 600) [CB 312 (firstn 312 (skipn 144 jk))])
    by (eapply rw_cells_transport; [exact JKR5| exact MU6| exact WM6| (cbn; repeat split; lia)]).
  (* the owned blocks lie outside [lo, sp0) *)
  pose proof LAWS as LW2. destruct LW2 as (_ & _ & L_sep & _).
  pose proof (L_sep _ _ _ _ _ _ _ (proj1 HB5)) as SEP5.
  apply Forall_inv_tail in SEP5. apply Forall_inv in SEP5. cbn [fst snd] in SEP5.
  assert (CBB6 : bytes_at psegs m6 (addr p) (zbytes cb)).
  { eapply bytes_at_transport; [exact CBB5| exact MU6|]. unfold zbytes. rewrite length_map. cbn. split; [lia| exact I]. }
  (* r5: both blocks, whole, writable and holding bytes at uncompress2's call (W4 wrote only the length cells) *)
  assert (PWR6 : wr_at psegs m6 (addr p) B) by (eapply wr_at_transport; [exact PWR5| exact WM6]).
  assert (PBS6 : exists bs : list byte, Z.of_nat (length bs) = B /\ bytes_at psegs m6 (addr p) bs).
  { destruct PBS5 as (pbs & PBL & PBS). exists pbs. split; [exact PBL|].
    eapply bytes_at_transport; [exact PBS| exact MU6|]. rewrite PBL. cbn. split; [lia| exact I]. }
  pose proof (L_sep _ _ _ _ _ _ _ (proj1 HB5)) as SEPQ.
  apply Forall_inv in SEPQ. cbn [fst snd] in SEPQ.
  assert (QWR6 : wr_at psegs m6 (addr q) n') by (eapply wr_at_transport; [exact RQW| exact WM6]).
  assert (QBS6 : exists bs : list byte, Z.of_nat (length bs) = n' /\ bytes_at psegs m6 (addr q) bs).
  { destruct RQS as (qbs & QBL & QBS). exists qbs. split; [exact QBL|].
    eapply bytes_at_transport; [exact QBS| exact MU6|]. rewrite QBL. cbn. split; [lia| exact I]. }
  change [C8 (wz N); CB 120 (firstn 120 (skipn 8 jk)); C8 (wz (Z.of_nat (length cb))); C8 (wz (Z.of_nat (length cb)))]
    with ([C8 (wz N)] ++ [CB 120 (firstn 120 (skipn 8 jk))] ++ [C8 (wz (Z.of_nat (length cb)))]
          ++ [C8 (wz (Z.of_nat (length cb)))]) in C448'.
  apply rwc_app in C448'. destruct C448' as [CN C448'']. apply rwc_app in C448''. destruct C448'' as [CJ C448'''].
  apply rwc_app in C448'''. destruct C448''' as [CA0 CC].
  cbn [cells_size csize] in CJ, CA0, CC.
  assert (CN' : rw_cells psegs m6 (bv_unsigned fp + 456) [C8 (wz N)]) by (eapply rwc_eq; [exact CN| lia]).
  assert (CJ' : rw_cells psegs m6 (bv_unsigned fp + 464) [CB 120 (firstn 120 (skipn 8 jk))]) by (eapply rwc_eq; [exact CJ| lia]).
  assert (CA : rw_cells psegs m6 (bv_unsigned fp + 584) [C8 (wz (Z.of_nat (length cb)))]) by (eapply rwc_eq; [exact CA0| lia]).
  assert (CC' : rw_cells psegs m6 (bv_unsigned fp + 592) [C8 (wz (Z.of_nat (length cb)))])
    by (eapply rwc_eq; [exact CC| lia]).
  (* uncompress2 *)
  apply implM_ebind. eapply implM_mono.
  { apply (UNCOMPRESS2 [] [] [] q p n' B N (bv_unsigned fp + 456) (bv_unsigned fp + 584) cb); [| | | | ].
    - eapply call_env; [exact LAWS| exact (proj1 HB6)| lia].
    - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact CN'|]. split; [exact CA|]. split; [lia|]. split; [lia|].
      split; [replace (bv_unsigned fp + 456) with (bv_unsigned fp + 8 * 57) by lia; exact (mod8_of16 _ _ FAL)|].
      split; [replace (bv_unsigned fp + 584) with (bv_unsigned fp + 8 * 73) by lia; exact (mod8_of16 _ _ FAL)|].
      split; [eapply L_cframe; [exact ENV0| lia| lia]|].
      split; [eapply L_cframe; [exact ENV0| lia| lia]|].
      split; [exact CBB6|]. split; [exact CBF|]. split; [lia|]. split; [unfold RT_INPUT_CAP in SMALL; lia|].
      split; [reflexivity|]. split; [lia|]. split; [lia|].
      split; [exact (conj QWR6 QBS6)| exact (conj PWR6 PBS6)].
    - pose proof (CS RCUncompress2). lia.
    - exact FAL.
    - exact FRM4. }
  intros [[uret outb] slen] s5 ms10 POST.
  destruct POST as (t0f & t1f & t2f & a0f & a1f & a2f & a3f & a4f & a5f & a6f & a7f & t3f & t4f & t5f & t6f & Ff & fcf
                    & m7 & -> & FRM5 & ENV6 & FRAME6 & KEEP6 & (RU0 & RUOK)).
  cbv beta iota. apply implM_mchk. intros HU. subst uret. subst a0f.
  destruct (RUOK eq_refl) as (OB & OBF & OBL & DL1 & DL2).
  destruct ((rlen outb =? N) && (slen =? rlen cb)) eqn:CHK; cbn [negb]; [| apply implM_eabort].
  apply andb_prop in CHK. destruct CHK as [CK1 CK2]. apply Z.eqb_eq in CK1. apply Z.eqb_eq in CK2.
  unfold rlen in CK1, CK2.
  assert (HB7 : hb c s00 m00 sp0 tp lo pl P N rest sv [(q, n'); (p, B)] s5 m7).
  { eapply hb_call; [exact HB6| exact ENV0| exact FRAME6| exact ENV6| lia| lia| lia| lia| lia| exact LEN| |].
    - constructor; [cbn; lia| constructor; [cbn; lia| constructor]].
    - intros a Ha Hn.
      assert (Hr : (bv_unsigned fp + 456 <= a < bv_unsigned fp + 456 + 8) \/
                   (bv_unsigned fp + 584 <= a < bv_unsigned fp + 584 + 8)).
      { destruct (Z_lt_le_dec a (bv_unsigned fp + 456)); destruct (Z_lt_le_dec a (bv_unsigned fp + 464));
          destruct (Z_lt_le_dec a (bv_unsigned fp + 584)); destruct (Z_lt_le_dec a (bv_unsigned fp + 592)); try lia;
          (exfalso; apply Hn; cbn [outside]; split; [lia| split; [lia| exact I]]). }
      destruct Hr as [Hr|Hr];
        [apply (rwc_rw m7 (bv_unsigned fp + 456) _ DL1)| apply (rwc_rw m7 (bv_unsigned fp + 584) _ DL2)];
        cbn [cells_size csize]; lia. }
  assert (CC7 : rw_cells psegs m7 (bv_unsigned fp + 592) [C8 (wz (Z.of_nat (length cb)))]).
  { eapply carry; [exact FRAME6| exact CC'| lia| (cbn; repeat split; lia)]. }
  assert (JKR7 : rw_cells psegs m7 (bv_unsigned fp + 600) [CB 312 (firstn 312 (skipn 144 jk))])
    by (eapply carry; [exact FRAME6| exact JKR6| lia| (cbn; repeat split; lia)]).
  assert (JKS7 : rw_cells psegs m7 (bv_unsigned fp + 464) [CB 120 (firstn 120 (skipn 8 jk))])
    by (eapply carry; [exact FRAME6| exact CJ'| lia| (cbn; repeat split; lia)]).
  assert (L7 : rw_cells psegs m7 (bv_unsigned fp + 456)
                 [C8 (wz N); CB 120 (firstn 120 (skipn 8 jk)); C8 (wz (Z.of_nat (length cb))); C8 (wz (Z.of_nat (length cb)))]).
  { change [C8 (wz N); CB 120 (firstn 120 (skipn 8 jk)); C8 (wz (Z.of_nat (length cb))); C8 (wz (Z.of_nat (length cb)))]
      with ([C8 (wz N)] ++ [CB 120 (firstn 120 (skipn 8 jk))] ++ [C8 (wz (Z.of_nat (length cb)))]
            ++ [C8 (wz (Z.of_nat (length cb)))]).
    apply (rwc_join _ _ (bv_unsigned fp + 464)); [rewrite <- CK1; exact DL1| |cbn; lia].
    apply (rwc_join _ _ (bv_unsigned fp + 584)); [exact JKS7| |cbn; lia].
    apply (rwc_join _ _ (bv_unsigned fp + 592)); [rewrite <- CK2; exact DL2| exact CC7| cbn; lia]. }
  rewrite ret_pc_even by (unfold U_rt_entry_mem.lm_ret_u2; first [lia| reflexivity]).
  (* the two frees and the walk to run_init, shared by both branches below *)
  assert (TAIL : forall (t0x t1x t2x a1x a2x a3x a4x a5x a6x a7x t3x t4x t5x t6x : word) (Fx : bvmap 5 word) (fcx : bv 32)
            (mx : mem) (sx : St) (v448 v456 v464 : word),
            hb c s00 m00 sp0 tp lo pl P N rest sv [(q, n'); (p, B)] sx mx -> frm0 fcx ->
            rw_cells psegs mx (bv_unsigned fp + 456) [C8 v456; CB 120 (firstn 120 (skipn 8 jk)); C8 v448; C8 v464] ->
            rw_cells psegs mx (bv_unsigned fp + 600) [CB 312 (firstn 312 (skipn 144 jk))] ->
            implM psegs (e_bind e (e_free e q) (fun _ => e_free e p)) sx
              (fun _ s' ms' => evt psegs (ri_pre c s00 m00 sp0 gp tp lo pl P N rest sv s6 s7 s8 s9 s10 s11 s') ms')
              (MS (mkR (wz U_rt_entry_mem.lm_ret_f1) fp gp tp t0x t1x t2x (wz N) (wz P) (wz (addr q))
                       a1x a2x a3x a4x a5x a6x a7x (wz (addr p)) (wz (addr q)) (wz (bv_unsigned fp + 56)) (wz 205)
                       s6 s7 s8 s9 s10 s11 t3x t4x t5x t6x)
                  Fx (wz U_rt_entry_mem.lm_free) fcx None mx (seg_rom psegs))).
  { intros until v464. intros HBx FRMx LX JX.
    apply implM_ebind. eapply implM_mono.
    { apply (FREE [] [(p, B)] q n'); [| | | | ].
      - eapply call_env; [exact LAWS| exact (proj1 HBx)| lia].
      - reflexivity.
      - pose proof (CS RCFree). lia.
      - exact FAL.
      - exact FRMx. }
    intros [] sy msy POST.
    destruct POST as (t0y & t1y & t2y & a0y & a1y & a2y & a3y & a4y & a5y & a6y & a7y & t3y & t4y & t5y & t6y & Fy & fcy
                      & my & -> & FRMy & ENVy & FRAMEy & KEEPy & _).
    assert (HBy : hb c s00 m00 sp0 tp lo pl P N rest sv [(p, B)] sy my).
    { eapply hb_call; [exact HBx| exact ENV0| exact FRAMEy| exact ENVy| lia| lia| lia| lia| lia| exact LEN| constructor|].
      intros a Ha Hn. exfalso. apply Hn. exact I. }
    assert (LY : rw_cells psegs my (bv_unsigned fp + 456) [C8 v456; CB 120 (firstn 120 (skipn 8 jk)); C8 v448; C8 v464])
      by (eapply carry; [exact FRAMEy| exact LX| lia| exact I]).
    assert (JY : rw_cells psegs my (bv_unsigned fp + 600) [CB 312 (firstn 312 (skipn 144 jk))])
      by (eapply carry; [exact FRAMEy| exact JX| lia| exact I]).
    rewrite ret_pc_even by (unfold U_rt_entry_mem.lm_ret_f1; first [lia| reflexivity]).
    pose proof U_rt_entry_mem.lm_w7_proof as W7. unfold U_rt_entry_mem.lm_w7_stmt in W7.
    eapply implM_evt.
    { apply (W7 (wz U_rt_entry_mem.lm_ret_f1) fp gp tp t0y t1y t2y (wz N) (wz P) a0y a1y a2y a3y a4y a5y a6y a7y
               (wz (addr q)) (wz (bv_unsigned fp + 56)) (wz 205) s6 s7 s8 s9 s10 s11 t3y t4y t5y t6y Fy fcy my (addr p)). }
    intros msz ->.
    eapply implM_mono.
    { apply (FREE [] [] p B); [| | | | ].
      - eapply call_env; [exact LAWS| exact (proj1 HBy)| lia].
      - reflexivity.
      - pose proof (CS RCFree). lia.
      - exact FAL.
      - exact FRMy. }
    intros [] sz msz POST.
    destruct POST as (t0z & t1z & t2z & a0z & a1z & a2z & a3z & a4z & a5z & a6z & a7z & t3z & t4z & t5z & t6z & Fz & fcz
                      & mz & -> & FRMz & ENVz & FRAMEz & KEEPz & _).
    assert (HBz : hb c s00 m00 sp0 tp lo pl P N rest sv [] sz mz).
    { eapply hb_call; [exact HBy| exact ENV0| exact FRAMEz| exact ENVz| lia| lia| lia| lia| lia| exact LEN| constructor|].
      intros a Ha Hn. exfalso. apply Hn. exact I. }
    assert (LZ : rw_cells psegs mz (bv_unsigned fp + 456) [C8 v456; CB 120 (firstn 120 (skipn 8 jk)); C8 v448; C8 v464])
      by (eapply carry; [exact FRAMEz| exact LY| lia| exact I]).
    assert (JZ : rw_cells psegs mz (bv_unsigned fp + 600) [CB 312 (firstn 312 (skipn 144 jk))])
      by (eapply carry; [exact FRAMEz| exact JY| lia| exact I]).
    rewrite ret_pc_even by (unfold U_rt_entry_mem.lm_ret_f2; first [lia| reflexivity]).
    pose proof U_rt_entry_mem.lm_w8_proof as W8. unfold U_rt_entry_mem.lm_w8_stmt in W8.
    eapply evt_mono.
    { apply (W8 (wz U_rt_entry_mem.lm_ret_f2) fp gp tp t0z t1z t2z (wz N) (wz P) a0z a1z a2z a3z a4z a5z a6z a7z
               (wz (addr p)) (wz (addr q)) (wz (bv_unsigned fp + 56)) (wz 205) s6 s7 s8 s9 s10 s11 t3z t4z t5z t6z Fz fcz
               mz); lia. }
    intros ms' ->.
    destruct HBz as (Ez & FRz & PCz & CUz & DAz & CLz & SVz & STz).
    unfold ri_pre. cbv zeta. fold fp.
    exists t0z, t1z, t2z, a2z, a3z, a4z, a5z, a6z, a7z, (wz (addr p)), (wz 205),
      t3z, t4z, t5z, t6z, Fz, fcz, mz.
    split; [reflexivity|]. split; [exact FRMz|]. split; [exact Ez|]. split; [exact FRz|].
    rewrite HFP.
    split; [exact PCz|].
    split; [split; [exact CUz| split; [exact DAz| split; [exact LEN| split; [exact HP| split; [exact HN| exact HPN]]]]]|].
    split; [exact CLz|].
    split.
    { exists (cells_bytes [C8 v456; CB 120 (firstn 120 (skipn 8 jk)); C8 v448; C8 v464; CB 312 (firstn 312 (skipn 144 jk))]).
      apply (rw_cells_merge psegs mz (bv_unsigned sp0 - 992 + 456) [] [C8 v456; CB 120 (firstn 120 (skipn 8 jk)); C8 v448; C8 v464; CB 312 (firstn 312 (skipn 144 jk))] []).
      change ([] ++ [C8 v456; CB 120 (firstn 120 (skipn 8 jk)); C8 v448; C8 v464; CB 312 (firstn 312 (skipn 144 jk))] ++ [])
        with ([C8 v456; CB 120 (firstn 120 (skipn 8 jk)); C8 v448; C8 v464] ++ [CB 312 (firstn 312 (skipn 144 jk))]).
      apply (rwc_join _ _ (bv_unsigned sp0 - 992 + 600)); [rewrite <- HFP; exact LZ| rewrite <- HFP; exact JZ| cbn; lia]. }
    split; [exact SVz| exact STz]. }
  destruct (Z.eqb_spec N 0) as [HN0|HN0].
  - (* no data: nothing to compare (W5z) *)
    cbn [orb negb].
    clear LD CK1. subst N.
    pose proof U_rt_entry_mem.lm_w5z_proof as W5Z. unfold U_rt_entry_mem.lm_w5z_stmt in W5Z.
    eapply implM_evt.
    { apply (W5Z (wz U_rt_entry_mem.lm_ret_u2) fp gp tp t0f t1f t2f a1f a2f a3f a4f a5f a6f a7f (wz (addr p))
               (wz (bv_unsigned fp + 56)) (wz 205) s6 s7 s8 s9 s10 s11 t3f t4f t5f t6f Ff fcf m7 P (addr q)
               (Z.of_nat (length cb)) (firstn 120 (skipn 8 jk))); first [exact (proj1 L7)| lia]. }
    intros ms11 (a1' & ->).
    eapply TAIL; [exact HB7| exact FRM5| exact L7| exact JKR7].
  - (* compare the round trip with the data (W5c, memcmp, W6) *)
    cbn [orb].
    destruct (leqb outb (map (fun b => bv_unsigned b) rest)) eqn:LQ; cbn [negb]; [| apply implM_eabort].
    unfold leqb in LQ. destruct (list_eq_dec Z.eq_dec outb (map (fun b => bv_unsigned b) rest)) as [EQ|NE];
      [| discriminate].
    pose proof U_rt_entry_mem.lm_w5c_proof as W5C. unfold U_rt_entry_mem.lm_w5c_stmt in W5C.
    eapply implM_evt.
    { apply (W5C (wz U_rt_entry_mem.lm_ret_u2) fp gp tp t0f t1f t2f a1f a2f a3f a4f a5f a6f a7f (wz (addr p))
               (wz (bv_unsigned fp + 56)) (wz 205) s6 s7 s8 s9 s10 s11 t3f t4f t5f t6f Ff fcf m7 N P (addr q)
               (Z.of_nat (length cb)) (firstn 120 (skipn 8 jk))); first [exact (proj1 L7)| (unfold RT_INPUT_CAP in SMALL; lia)]. }
    intros ms11 ->.
    apply implM_tt. apply implM_bind'. eapply implM_mono.
    { apply (MEMCMP [(q, n'); (p, B)] (addr q) P outb (map (fun b => bv_unsigned b) rest)
               ltac:(rewrite length_map; lia)); [| | | | ].
      - eapply call_env; [exact LAWS| exact (proj1 HB7)| lia].
      - split; [reflexivity|]. split; [reflexivity|]. split; [rewrite CK1; reflexivity|].
        split; [exact OB|].
        split; [rewrite zbytes_map; apply bytes_of_roc; exact (proj1 (proj2 (proj2 (proj2 (proj2 HB7)))))|].
        split; [exact OBF| apply bytes_rng].
      - pose proof (CS RCMemcmp). lia.
      - exact FAL.
      - exact FRM5. }
    intros [] s6' ms12 POST.
    destruct POST as (t0g & t1g & t2g & a0g & a1g & a2g & a3g & a4g & a5g & a6g & a7g & t3g & t4g & t5g & t6g & Fg & fcg
                      & m8 & -> & FRMg & ENVg & FRAMEg & KEEPg & RMg).
    assert (A0 : a0g = wz 0).
    { apply (proj2 RMg) in EQ. rewrite <- (Z_to_bv_bv_unsigned a0g), EQ. reflexivity. }
    subst a0g.
    assert (HB8 : hb c s00 m00 sp0 tp lo pl P N rest sv [(q, n'); (p, B)] s6' m8).
    { eapply hb_call; [exact HB7| exact ENV0| exact FRAMEg| exact ENVg| lia| lia| lia| lia| lia| exact LEN| constructor|].
      intros a Ha Hn. exfalso. apply Hn. exact I. }
    assert (L8 : rw_cells psegs m8 (bv_unsigned fp + 456)
                   [C8 (wz N); CB 120 (firstn 120 (skipn 8 jk)); C8 (wz (Z.of_nat (length cb))); C8 (wz (Z.of_nat (length cb)))])
      by (eapply carry; [exact FRAMEg| exact L7| lia| exact I]).
    assert (J8 : rw_cells psegs m8 (bv_unsigned fp + 600) [CB 312 (firstn 312 (skipn 144 jk))])
      by (eapply carry; [exact FRAMEg| exact JKR7| lia| exact I]).
    rewrite ret_pc_even by (unfold U_rt_entry_mem.lm_ret_mc; first [lia| reflexivity]).
    pose proof U_rt_entry_mem.lm_w6_proof as W6. unfold U_rt_entry_mem.lm_w6_stmt in W6.
    eapply implM_evt.
    { apply (W6 (wz U_rt_entry_mem.lm_ret_mc) fp gp tp t0g t1g t2g a1g a2g a3g a4g a5g a6g a7g (wz (addr p))
               (wz (bv_unsigned fp + 56)) (wz 205) s6 s7 s8 s9 s10 s11 t3g t4g t5g t6g Fg fcg m8 N P (addr q)). }
    intros ms13 ->.
    eapply TAIL; [exact HB8| exact FRMg| exact L8| exact J8].
Qed.

(** ** The whole-file pass: from the mode dispatch in whole-file mode, [moneshot] then any continuation that run_init's
    call refines *)
Theorem m2_whole : forall {Bt : Type} (K : @M St Bt) (Q : Bt -> St -> machine_state -> Prop)
    (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (pl : rt_plan) (P N : Z)
    (rest : list byte) (sv : list cell) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (Fr : bvmap 5 word) (fc : bv 32) (m : mem),
  let fp := wz (bv_unsigned sp0 - 992) in
  env c s00 m00 [] sp0 tp lo -> frm0 fc -> bv_unsigned sp0 mod 16 = 0 ->
  0 <= lo -> lo + 32 <= bv_unsigned fp -> bv_unsigned fp + 992 = bv_unsigned sp0 ->
  (forall k, 0 <= cstk k /\ lo + cstk k <= bv_unsigned fp) ->
  cur_ok m (bv_unsigned fp) lo P N rest -> plan_cells m (bv_unsigned fp + 8) pl -> p_file pl = false ->
  -1 <= s_level (p_set pl) <= 9 ->
  (exists jk : list byte, rw_cells psegs m (bv_unsigned fp + 456) [CB 456 jk]) ->
  rw_cells psegs m (bv_unsigned fp + 912) sv ->
  munch [(bv_unsigned fp - 32, bv_unsigned fp + 992)] m00 m -> wmono psegs m00 m -> mem_inv psegs m ->
  client c s00 sp0 P N ->
  (forall s' ms', ri_pre c s00 m00 sp0 gp tp lo pl P N rest sv s6 s7 s8 s9 s10 s11 s' ms' ->
     implM psegs K s' Q ms') ->
  implM psegs (e_bind e (moneshot e z pl (map (fun b => bv_unsigned b) rest)) (fun _ => K)) s00 Q
    (MS (mkR (wz lf_ret_i2) fp gp tp t0 t1 t2 (wz N) (wz (bv_unsigned fp + 456)) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (bv_unsigned fp + 456)) (wz lf_itab) (wz (bv_unsigned fp + 56)) (wz 205)
             s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        Fr (wz lf_dispatch) fc None m (seg_rom psegs)).
Proof using St ptr Cl e z addr env frame client cstk LAWS MON L_fdrop L_fclient L_cmono BOUND MALLOC FREE COMPRESS2 UNCOMPRESS2 L_cframe MEMCMP.
  intros Bt K Q c s00 m00 sp0 gp tp lo pl P N rest sv t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    Fr fc m fp ENV0 FRM AL L0 L1 L2 CS CUR PLC PF LVR JK SV MU WM MI CLI KH.
  destruct (Z_le_gt_dec N RT_INPUT_CAP) as [SM|BG].
  - apply implM_ebind. eapply implM_mono.
    + eapply m2w_small; eassumption.
    + intros [] s' ms' H. eapply implM_evt; [exact H| exact (KH s')].
  - eapply m2w_big; try eassumption. lia.
Qed.

End Whole.
