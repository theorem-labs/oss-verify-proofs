(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                    REPLACE draft of live ZL2W/RtM2UWhole.v md5                                  (G380 route (E)): the compress2 post gives C2E; the uncompress2 call discharges the k = 0 conjunct from it. *)
(** * ZL2W.RtM2UWhole — the whole-file pass of zlib-98kb's UBSan harness (       ,           ; the UBSan twin of
                's RtM2Whole): from the mode dispatch (UU_rt_plan_chain's [plan_postU], after rt_take returned) in
      whole-file mode, the model's [moneshot], then any continuation that run_init's call refines ([ri_preU]).

    UBSan differences from the plain file:
    - the frame is 1008 bytes (v6): the plan at fp + 8, rt_take's out cell (the data pointer) at fp + 0, the cursor
      at fp + 440 already advanced to the end, the calls' scratch [fp + 456, fp + 912), the saved registers at
      fp + 912;
    - rt_xmalloc is CALLED ([xmalloc_hb]: its 16-byte frame around malloc's contract; NULL aborts in the model);
    - the lengths are the plain v6 file's: dlen fp + 456, the file mode's struct stat (120 bytes) at fp + 464, slen
      fp + 584, destLen fp + 592.
    The callee contracts are the kit's Section hypotheses.
             (          ,              group A2): PORTED to the v6 harness frame, as the plain twin RtM2Whole on v6:
    the offsets moved, and the length cells and the W4 / W5c / W5z walks take the plain v6 cell block
    [dlen; 120 bytes; slen; CL]. *)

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
  Ubsan.ZL2W.RtM2UKit Ubsan.ZL2W.RtM2UWholeKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.UU_rt_entry_plan
  Ubsan.ZL2W.UU_rt_entry_mem Ubsan.ZL2W.UU_rt_alloc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkMem.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageU.rtu_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section WholeU.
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
Hypothesis L_cframe : forall c s m O (sp : word) tp lo s' (sp' : word) A n,
  env c s m O sp tp lo -> bv_unsigned sp' <= A -> A + n <= bv_unsigned sp -> client c s' sp' A n.
Hypothesis MEMCMP : rt_memcmp_spec addr env frame cstk.

Local Notation hb := (RtM2UWholeKit.hb env frame client).

(** r5 (uncompress2's four facts): a kept block stays writable *)
Lemma wr_at_keeps_w : forall K (m m' : mem) a n lo hi, keeps psegs K m m' -> In (lo, hi) K -> lo <= a ->
  a + n <= hi -> wr_at psegs m a n -> wr_at psegs m' a n.
Proof.
  intros K m m' a n lo hi HK Hin H1 H2 (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|].
  intros i Hi. destruct (HK (wa (a + i))) as [_ HW]; [| apply HW; apply W2; exact Hi].
  rewrite wa_unsigned by lia. clear - Hin H1 H2 Hi. induction K as [|[l h] K IH]; [contradiction|].
  cbn [outside]. intros [Hn Ho]. destruct Hin as [E|Hin]; [injection E as -> ->; apply Hn; lia| exact (IH Hin Ho)].
Qed.

(** At run_init's call, as both whole-file paths leave it (UU_rt_entry_mem W8 / UU_rt_entry_plan Dwb, the same
    return address lmu_ret_ri): s0 = the data's length, s1 = the data, a0 = &r (fp + 592), a1 = &plan (fp + 8); the
    harness's facts [hb] with nothing owned, and the scratch area.  s4 .. s6 are the dispatch's, kept by both
    paths (the in-memory loop's first segment reads s4 / s5). *)
Definition ri_preU (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (pl : rt_plan) (P N : Z)
    (rest : list byte) (sv : list cell) (s4 s5 s6 s7 s8 s9 s10 s11 : word) (s : St) (ms : machine_state) : Prop :=
  let fp := wz (bv_unsigned sp0 - 1008) in
  exists (t0 t1 t2 a2 a3 a4 a5 a6 a7 s2 s3 t3 t4 t5 t6 : word) (Fr : bvmap 5 word) (fc : bv 32) (m : mem),
    ms = MS (mkR (wz UU_rt_entry_mem.lmu_ret_ri) fp gp tp t0 t1 t2 (wz N) (wz P) (wz (bv_unsigned fp + 592))
                 (wz (bv_unsigned fp + 8)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            Fr (wz rtu_run_init_entry) fc None m (seg_rom psegs)
    /\ frm0 fc
    /\ hb c s00 m00 sp0 tp lo pl P N rest sv [] s m
    /\ (exists jk : list byte, rw_cells psegs m (bv_unsigned fp + 456) [CB 456 jk]).

(** A harness write in its free stack below the frame (rt_xmalloc's own frame). *)
Lemma hb_push : forall c s00 m00 (sp0 tp : word) lo pl P N rest sv O s m m' W,
  hb c s00 m00 sp0 tp lo pl P N rest sv O s m ->
  munch W m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  0 <= lo -> lo + 48 <= bv_unsigned sp0 - 1008 -> P + N + 8 <= lo -> 0 <= P -> 0 <= N -> length rest = Z.to_nat N ->
  Forall (fun iv => lo <= fst iv /\ snd iv <= bv_unsigned sp0 - 1008) W ->
  hb c s00 m00 sp0 tp lo pl P N rest sv O s m'.
Proof using St ptr Cl addr env frame client LAWS.
  intros c s00 m00 sp0 tp lo pl P N rest sv O s m m' W (E & FR & PC & CU & DA & CL & SV & ST) MU WM MI
    L0 L1 HPN HP HN LEN HW.
  assert (DX : forall A n, A + n <= lo \/ bv_unsigned sp0 - 1008 <= A -> disjoint_from W A n).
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

(** rt_xmalloc(n) from the harness frame: its walk (a 16-byte frame) around malloc's contract; NULL aborts in the
    model.  Back at the return address with the block owned, the harness's facts, and every cell at or above fp
    kept. *)
Lemma xmalloc_hb : forall {Bt : Type} (k : ptr -> @M St Bt) (Q : Bt -> St -> machine_state -> Prop)
    (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (pl : rt_plan) (P N : Z) (rest : list byte)
    (sv : list cell) (O : list (ptr * Z)) (s : St) (m : mem) (n RA : Z)
    (t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  let fp := wz (bv_unsigned sp0 - 1008) in
  let n1 := if n =? 0 then 1 else n in
  hb c s00 m00 sp0 tp lo pl P N rest sv O s m -> env c s00 m00 [] sp0 tp lo -> frm0 fc ->
  bv_unsigned sp0 mod 16 = 0 -> 0 <= lo -> lo + 48 <= bv_unsigned fp -> bv_unsigned fp + 1008 = bv_unsigned sp0 ->
  P + N + 8 <= lo -> 0 <= P -> 0 <= N -> length rest = Z.to_nat N ->
  0 <= cstk RCMalloc -> lo + 16 + cstk RCMalloc <= bv_unsigned fp ->
  0 <= n < 2 ^ 62 -> 0 <= RA < 2 ^ 64 -> RA mod 2 = 0 ->   (* r4: 2^62, rt_malloc_spec widened (       mirror) *)
  (forall (q : ptr) (s' : St) (m' : mem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
          (F' : bvmap 5 word) (fc' : bv 32),
     hb c s00 m00 sp0 tp lo pl P N rest sv ((q, n1) :: O) s' m' -> frm0 fc' ->
     keeps psegs (fp_of addr O) m m' ->
     (forall A cs, bv_unsigned fp <= A -> rw_cells psegs m A cs -> rw_cells psegs m' A cs) ->
     0 < addr q -> addr q mod 16 = 0 -> addr q + n1 < 2 ^ 63 -> wr_at psegs m' (addr q) n1 ->
     (exists bs : list byte, Z.of_nat (length bs) = n1 /\ bytes_at psegs m' (addr q) bs) ->
     Forall (fun iv => addr q + n1 <= fst iv \/ snd iv <= addr q) (fp_of addr O) ->
     implM psegs (k q) s' Q
       (MS (mkR (wz RA) fp gp tp t0' t1' t2' s0 s1 (wz (addr q)) a1' a2' a3' a4' a5' a6' a7'
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F' (wz RA) fc' None m' (seg_rom psegs))) ->
  implM psegs (e_bind e (xmalloc e n) k) s Q
    (MS (mkR (wz RA) fp gp tp t0 t1 t2 s0 s1 (wz n) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6) F (wz rtu_xmalloc_entry) fc None m (seg_rom psegs)).
Proof.
  intros Bt k Q c s00 m00 sp0 gp tp lo pl P N rest sv O s m n RA t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
    s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc fp n1 HB ENV0 FRM AL L0 L1 L2 HPN HP HN LEN CS0 CS1 NR RAR RAE KH.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (HFP : bv_unsigned fp = bv_unsigned sp0 - 1008) by lia.
  assert (N1R : 0 < n1 < 2 ^ 62) by (unfold n1; destruct (Z.eqb_spec n 0); lia).
  pose proof LAWS as LW.
  destruct LW as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono & L_above
                  & L_csep & L_cwrite).
  pose proof HB as (E & FR & PC & CU & DA & CL & SV & ST).
  pose proof (L_stk _ _ _ _ _ _ _ E) as STK0.
  (* the model: malloc(n ? n : 1), NULL aborts *)
  apply (implM_xmalloc e MON). fold n1.
  (* rt_xmalloc's segment 1: its 16-byte frame, on to malloc *)
  pose proof UU_rt_alloc.rtu_xmalloc_s1_proof as X1. unfold UU_rt_alloc.rtu_xmalloc_s1_stmt in X1.
  eapply implM_evt.
  { apply (X1 (wz RA) fp gp tp t0 t1 t2 s0 s1 (wz n) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m lo).
    - exact (proj1 (stk_split psegs m lo (bv_unsigned fp) (bv_unsigned sp0) STK0 ltac:(lia))).
    - lia.
    - exact (L_mi _ _ _ _ _ _ _ E). }
  intros ms1 (a1x & jk & m1 & -> & FR1 & STK1 & MU1 & WM1 & MI1).
  replace (if bv_unsigned (wz n) =? 0 then 1 else bv_unsigned (wz n)) with n1
    by (rewrite unsigned_lit by lia; reflexivity).
  set (sp1 := wz (bv_unsigned fp - 16)) in *.
  assert (HS1 : bv_unsigned sp1 = bv_unsigned fp - 16) by (apply unsigned_lit; lia).
  assert (HB1 : hb c s00 m00 sp0 tp lo pl P N rest sv O s m1).
  { eapply hb_push; [exact HB| exact MU1| exact WM1| exact MI1| lia| lia| lia| lia| lia| exact LEN|].
    constructor; [cbn; lia| constructor]. }
  (* malloc *)
  eapply implM_mono.
  { apply (MALLOC O n1 ltac:(lia)); [| | | | ].
    - eapply call_env; [exact LAWS| exact (proj1 HB1)| rewrite HS1; lia].
    - reflexivity.
    - rewrite HS1. lia.
    - rewrite HS1. Z.div_mod_to_equations. lia.
    - exact FRM. }
  intros [q|] s2' ms2 POST; [| exact I].
  destruct POST as (t0c & t1c & t2c & a0c & a1c & a2c & a3c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & Fc & fcc
                    & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & (RA0 & QP & QAL & QB & QWR & QBS & QSEP)).
  subst a0c.
  rewrite ret_pc_even by (unfold UU_rt_alloc.rtu_xmalloc_ret1; first [lia| reflexivity]).
  (* rt_xmalloc's frame cells, kept by malloc (no client writes) *)
  assert (FR2 : rw_cells psegs m2 (bv_unsigned fp - 16) [CB 8 jk; C8 (wz RA)]).
  { eapply (carry addr env frame client LAWS); [exact FRAME2| exact FR1| rewrite HS1; lia| exact I]. }
  (* rt_xmalloc's segment 2: return the block *)
  pose proof UU_rt_alloc.rtu_xmalloc_s2_proof as X2.
  unfold UU_rt_alloc.rtu_xmalloc_s2_stmt, UU_rt_alloc.rtu_alloc_s2_stmt in X2.
  eapply implM_evt.
  { apply (X2 (wz UU_rt_alloc.rtu_xmalloc_ret1) sp1 gp tp t0c t1c t2c s0 s1 (wz (addr q)) a1c a2c a3c a4c a5c a6c a7c
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3c t4c t5c t6c (wz RA) jk Fc fcc m2 lo).
    - exact (L_stk _ _ _ _ _ _ _ ENV2).
    - rewrite HS1. lia.
    - rewrite HS1. exact FR2.
    - rewrite unsigned_lit by lia. lia.
    - exact (L_mi _ _ _ _ _ _ _ ENV2). }
  intros ms3 (-> & STK3).
  replace (wz (bv_unsigned sp1 + 16)) with fp
    by (rewrite HS1; replace (bv_unsigned fp - 16 + 16) with (bv_unsigned fp) by lia; symmetry;
        apply Z_to_bv_bv_unsigned).
  rewrite ret_pc_even by lia.
  (* back in the harness: [env] at fp, then the harness's facts *)
  assert (STKF : stk psegs m2 (bv_unsigned sp1) (bv_unsigned fp)).
  { rewrite HS1. split; [lia|]. split; [lia|]. intros a Ha.
    apply (rwc_rw m2 (bv_unsigned fp - 16) _ FR2). cbn [cells_size csize]. lia. }
  assert (ENVF : env c s2' m2 ((q, n1) :: O) fp tp lo).
  { eapply (ret_env addr env frame client LAWS); [exact ENV2| | rewrite HS1; lia| exact STKF].
    eapply call_env; [exact LAWS| exact (proj1 HB1)| lia]. }
  assert (FRF : frame c s s2' m1 m2 fp []).
  { eapply L_fmono; [exact FRAME2| rewrite HS1; lia| intros x Hx; exact Hx]. }
  assert (HB2 : hb c s00 m00 sp0 tp lo pl P N rest sv ((q, n1) :: O) s2' m2).
  { eapply (hb_call addr env frame client LAWS L_fdrop L_fclient);
      [exact HB1| exact ENV0| exact FRF| exact ENVF| lia| lia| lia| lia| lia| exact LEN| constructor|].
    intros a Ha Hn. exfalso. apply Hn. exact I. }
  apply (KH q s2' m2 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c Fc fcc HB2 FRM2).
  - (* the owned blocks: apart from rt_xmalloc's frame, kept by malloc *)
    eapply keeps_trans; [| exact KEEP2].
    eapply munch_keeps; [exact MU1| exact WM1|]. intros x Hx.
    destruct (not_outside_in _ _ Hx) as (l & h & HIn & Hlh).
    pose proof (L_ssep _ _ _ _ _ _ _ E) as SSEP. rewrite Forall_forall in SSEP. specialize (SSEP _ HIn).
    cbn [fst snd outside] in *. split; [lia| exact I].
  - intros A cs HA HC.
    eapply (carry addr env frame client LAWS); [exact FRAME2| | rewrite HS1; lia| exact I].
    eapply rw_cells_transport; [exact HC| exact MU1| exact WM1|]. cbn [disjoint_from]. split; [lia| exact I].
  - exact QP.
  - exact QAL.
  - exact QB.
  - exact QWR.
  - exact QBS.
  - exact QSEP.
Qed.

(** the moneshot cap: more than 2^28 bytes, no one-shot pass *)
Lemma moneshot_bigU : forall pl data, RT_INPUT_CAP < rlen data -> moneshot e z pl data = e_ret e tt.
Proof. intros pl data H. unfold moneshot. rewrite (proj2 (Z.ltb_lt _ _) H). reflexivity. Qed.

(** The large-input branch: the dispatch goes straight to run_init (Dwb), and the model's moneshot returns. *)
Lemma m2w_bigU : forall {Bt : Type} (K : @M St Bt) (Q : Bt -> St -> machine_state -> Prop)
    (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (pl : rt_plan) (P N : Z) (rest : list byte)
    (sv : list cell) (t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (Fr : bvmap 5 word) (fc : bv 32) (m : mem),
  let fp := wz (bv_unsigned sp0 - 1008) in
  hb c s00 m00 sp0 tp lo pl P N rest sv [] s00 m -> frm0 fc ->
  0 <= lo -> lo + 48 <= bv_unsigned fp -> bv_unsigned fp + 1008 = bv_unsigned sp0 ->
  length rest = Z.to_nat N -> 0 < P -> 0 <= N -> P + N + 8 <= lo -> p_file pl = false ->
  (exists jk : list byte, rw_cells psegs m (bv_unsigned fp + 456) [CB 456 jk]) ->
  RT_INPUT_CAP < N ->
  (forall s' ms', ri_preU c s00 m00 sp0 gp tp lo pl P N rest sv s4 s5 s6 s7 s8 s9 s10 s11 s' ms' ->
     implM psegs K s' Q ms') ->
  implM psegs (e_bind e (moneshot e z pl (map (fun b => bv_unsigned b) rest)) (fun _ => K)) s00 Q
    (MS (mkR (wz UU_rt_entry_plan.lfu_ret_take) fp gp tp t0 t1 t2 s0 s1 (wz N) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        Fr (wz UU_rt_entry_plan.lfu_ret_take) fc None m (seg_rom psegs)).
Proof.
  intros Bt K Q c s00 m00 sp0 gp tp lo pl P N rest sv t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 Fr fc m fp HB0 FRM L0 L1 L2 LEN HP HN HPN PF JK BIG KH.
  pose proof MON as (EB & ER & _ & _).
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (HFP : bv_unsigned fp = bv_unsigned sp0 - 1008) by lia.
  assert (LD : rlen (map (fun b => bv_unsigned b) rest) = N) by (unfold rlen; rewrite length_map; lia).
  rewrite moneshot_bigU by lia. rewrite EB, ER.
  pose proof HB0 as (E0 & FR0 & PC0 & (OUT0 & CUR0) & DA0 & CL0 & SV0 & ST0).
  pose proof PC0 as (PSET & PFM & PNI & PD & PI).
  rewrite PF in PFM. cbn [Z.b2z] in PFM.
  change [C4 (wz 0); C4 (wz (Z.b2z (p_finlast pl))); C4 (wz (Z.of_nat (p_nd pl)))]
    with ([C4 (wz 0)] ++ [C4 (wz (Z.b2z (p_finlast pl))); C4 (wz (Z.of_nat (p_nd pl)))]) in PFM.
  apply rwc_app in PFM. destruct PFM as [PFM0 PFM1].
  pose proof UU_rt_entry_plan.lfu_dwb_proof as DWB. unfold UU_rt_entry_plan.lfu_dwb_stmt in DWB.
  apply implM_evt with (P := fun ms' => ri_preU c s00 m00 sp0 gp tp lo pl P N rest sv s4 s5 s6 s7 s8 s9 s10 s11 s00 ms');
    [| intros ms' H; exact (KH s00 ms' H)].
  eapply evt_mono.
  { apply (DWB (wz UU_rt_entry_plan.lfu_ret_take) fp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
             s10 s11 t3 t4 t5 t6 Fr fc m P N).
    - lia.
    - lia.
    - rewrite HFP. exact (proj1 OUT0).
    - eapply roc_eq; [exact (proj1 PFM0)| lia].
    - lia.
    - unfold RT_INPUT_CAP in BIG. lia. }
  intros ms' ->.
  unfold ri_preU. cbv zeta. fold fp.
  exists t0, t1, t2, a2, a3, a4, a5, a6, a7, s2, s3, t3, t4, t5, t6, Fr, fc, m.
  split; [reflexivity|]. split; [exact FRM|]. split; [exact HB0| exact JK].
Qed.

(** The one-shot branch (at most 2^28 bytes): compressBound, rt_xmalloc, compress2, rt_xmalloc, uncompress2,
    memcmp, free, free, on to run_init's call. *)
Lemma m2w_smallU : forall (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (pl : rt_plan) (P N : Z)
    (rest : list byte) (sv : list cell)
    (t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (Fr : bvmap 5 word) (fc : bv 32) (m : mem),
  let fp := wz (bv_unsigned sp0 - 1008) in
  env c s00 m00 [] sp0 tp lo -> frm0 fc -> bv_unsigned sp0 mod 16 = 0 ->
  0 <= lo -> lo + 48 <= bv_unsigned fp -> bv_unsigned fp + 1008 = bv_unsigned sp0 ->
  (forall k, 0 <= cstk k /\ lo + 16 + cstk k <= bv_unsigned fp) ->
  hb c s00 m00 sp0 tp lo pl P N rest sv [] s00 m ->
  length rest = Z.to_nat N -> 0 < P -> 0 <= N -> P + N + 8 <= lo ->
  p_file pl = false -> -1 <= s_level (p_set pl) <= 9 ->
  (exists jk : list byte, rw_cells psegs m (bv_unsigned fp + 456) [CB 456 jk]) ->
  N <= RT_INPUT_CAP ->
  implM psegs (moneshot e z pl (map (fun b => bv_unsigned b) rest)) s00
    (fun _ s' ms' => evt psegs (ri_preU c s00 m00 sp0 gp tp lo pl P N rest sv s4 s5 s6 s7 s8 s9 s10 s11 s') ms')
    (MS (mkR (wz UU_rt_entry_plan.lfu_ret_take) fp gp tp t0 t1 t2 s0 s1 (wz N) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        Fr (wz UU_rt_entry_plan.lfu_ret_take) fc None m (seg_rom psegs)).
Proof.
  intros c s00 m00 sp0 gp tp lo pl P N rest sv t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 Fr fc m fp ENV0 FRM AL L0 L1 L2 CS HB0 LEN HP HN HPN PF LVR JK SMALL.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (HFP : bv_unsigned fp = bv_unsigned sp0 - 1008) by lia.
  assert (FAL : bv_unsigned fp mod 16 = 0) by (Z.div_mod_to_equations; lia).
  assert (LD : rlen (map (fun b => bv_unsigned b) rest) = N) by (unfold rlen; rewrite length_map; lia).
  pose proof LAWS as LW.
  destruct LW as (L_mi & L_stk & _ & _ & L_own & L_push & L_pop & _ & L_frefl & L_ftr & L_fmono & L_above & _).
  pose proof HB0 as (E0 & FR0 & PC0 & (OUT0 & CUR0) & DA0 & CL0 & SV0 & ST0).
  (* the file_mode cell *)
  pose proof PC0 as (PSET & PFM & PNI & PD & PI).
  rewrite PF in PFM. cbn [Z.b2z] in PFM.
  change [C4 (wz 0); C4 (wz (Z.b2z (p_finlast pl))); C4 (wz (Z.of_nat (p_nd pl)))]
    with ([C4 (wz 0)] ++ [C4 (wz (Z.b2z (p_finlast pl))); C4 (wz (Z.of_nat (p_nd pl)))]) in PFM.
  apply rwc_app in PFM. destruct PFM as [PFM0 PFM1].
  (* the model: the cap test fails; bound := compressBound n *)
  unfold moneshot. rewrite LD. rewrite (proj2 (Z.ltb_ge _ _) SMALL). cbv beta iota zeta.
  (* Dw: the dispatch to compressBound's call *)
  pose proof UU_rt_entry_plan.lfu_dw_proof as DW. unfold UU_rt_entry_plan.lfu_dw_stmt in DW.
  eapply implM_evt.
  { apply (DW (wz UU_rt_entry_plan.lfu_ret_take) fp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
             s10 s11 t3 t4 t5 t6 Fr fc m P N).
    - lia.
    - lia.
    - rewrite HFP. exact (proj1 OUT0).
    - eapply roc_eq; [exact (proj1 PFM0)| lia].
    - lia.
    - unfold RT_INPUT_CAP in SMALL. lia. }
  intros ms1 ->.
  (* compressBound: a leaf with no effect *)
  apply implM_tt. apply implM_bind'. eapply implM_mono.
  { apply (BOUND [] N ltac:(unfold RT_INPUT_CAP in SMALL; lia)); [| | | | ].
    - eapply call_env; [exact LAWS| exact E0| lia].
    - reflexivity.
    - pose proof (CS RCBound). lia.
    - exact FAL.
    - exact FRM. }
  intros [] s1' ms2 POST.
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m1 & -> & FRM1 & ENV2 & FRAME2 & KEEP2 & RB & RBR & RB30).
  assert (HB1 : hb c s00 m00 sp0 tp lo pl P N rest sv [] s1' m1).
  { eapply (hb_call addr env frame client LAWS L_fdrop L_fclient);
      [exact HB0| exact ENV0| exact FRAME2| exact ENV2| lia| lia| lia| lia| lia| exact LEN| constructor|].
    intros a Ha Hn. exfalso. apply Hn. exact I. }
  set (B := zc_bound z N) in *. subst a0b.
  rewrite ret_pc_even by (unfold UU_rt_entry_plan.lfu_ret_cb; first [lia| reflexivity]).
  (* W1: on to rt_xmalloc(B) *)
  pose proof UU_rt_entry_mem.lmu_w1_proof as W1. unfold UU_rt_entry_mem.lmu_w1_stmt in W1.
  eapply implM_evt.
  { apply (W1 (wz UU_rt_entry_plan.lfu_ret_cb) fp gp tp t0b t1b t2b a1b a2b a3b a4b a5b a6b a7b s2 s3 s4 s5 s6 s7 s8 s9
             s10 s11 t3b t4b t5b t6b Fb fcb m1 N P B); lia. }
  intros ms3 ->.
  (* the scratch area, carried over compressBound *)
  destruct JK as [jk JK0].
  assert (JK1 : rw_cells psegs m1 (bv_unsigned fp + 456) [CB 456 jk]).
  { eapply (carry addr env frame client LAWS); [exact FRAME2| exact JK0| lia| exact I]. }
  apply (xmalloc_hb _ _ c s00 m00 sp0 gp tp lo pl P N rest sv [] s1' m1 B UU_rt_entry_mem.lmu_ret_m1 t0b t1b t2b
           (wz N) (wz P) a1b a2b a3b a4b a5b a6b a7b s2 (wz B) s4 s5 s6 s7 s8 s9 s10 s11 t3b t4b t5b t6b Fb fcb);
    [exact HB1| exact ENV0| exact FRM1| exact AL| lia| exact L1| exact L2| lia| lia| lia| exact LEN|
     exact (proj1 (CS RCMalloc))| exact (proj2 (CS RCMalloc))| lia|
     unfold UU_rt_entry_mem.lmu_ret_m1; lia| unfold UU_rt_entry_mem.lmu_ret_m1; reflexivity|].
  intros p s2' m2 t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c Fc fcc HB2 FRM2 KEEP2' AG2 RAP RAAL RAB RWR
    RBS RDJ.
  fold fp in AG2 |- *.
  replace (if B =? 0 then 1 else B) with B in * by (rewrite (proj2 (Z.eqb_neq B 0)) by lia; reflexivity).
  (* the scratch area, cut into its cells *)
  assert (JK2 : rw_cells psegs m2 (bv_unsigned fp + 456) [CB 456 jk]) by (apply AG2; [lia| exact JK1]).
  (* v6: dlen (x472) at fp + 456, the file mode's struct stat (120 bytes) at fp + 464, slen (x464) at fp + 584,
     compress2's destLen (x480) at fp + 592, the rest of the area at fp + 600 *)
  destruct (rwc_w8 m2 (bv_unsigned fp + 456) 456 jk 128 JK2 ltac:(lia)) as [x464 X464].
  destruct (rwc_w8 m2 (bv_unsigned fp + 456) 456 jk 0 JK2 ltac:(lia)) as [x472 X472].
  destruct (rwc_w8 m2 (bv_unsigned fp + 456) 456 jk 136 JK2 ltac:(lia)) as [x480 X480].
  pose proof (rwc_cut m2 (bv_unsigned fp + 456) 456 jk 144 312 JK2 ltac:(lia)) as JKR.
  pose proof (rwc_cut m2 (bv_unsigned fp + 456) 456 jk 8 120 JK2 ltac:(lia)) as JKS.
  assert (X480' : rw_cells psegs m2 (bv_unsigned fp + 592) [C8 x480]) by (eapply rwc_eq; [exact X480| lia]).
  (* W2: destLen := B, on to compress2 *)
  pose proof HB2 as (E2 & FR2 & PC2 & _).
  destruct PC2 as (SET2 & _).
  unfold settings_cells in SET2.
  change [C4 (wz (s_level (p_set pl))); C4 (wz (s_strategy (p_set pl))); C4 (wz (s_format (p_set pl)));
          C4 (wz (s_window (p_set pl))); C4 (wz (s_wbits (p_set pl))); C4 (wz (s_mem (p_set pl)));
          C4 (wz (s_iwbits (p_set pl)))]
    with ([C4 (wz (s_level (p_set pl)))] ++ [C4 (wz (s_strategy (p_set pl))); C4 (wz (s_format (p_set pl)));
          C4 (wz (s_window (p_set pl))); C4 (wz (s_wbits (p_set pl))); C4 (wz (s_mem (p_set pl)));
          C4 (wz (s_iwbits (p_set pl)))]) in SET2.
  apply rwc_app in SET2. destruct SET2 as [LVC _].
  pose proof (L_mi _ _ _ _ _ _ _ E2) as MI2.
  pose proof UU_rt_entry_mem.lmu_w2_proof as W2. unfold UU_rt_entry_mem.lmu_w2_stmt in W2.
  eapply implM_evt.
  { apply (W2 (wz UU_rt_entry_mem.lmu_ret_m1) fp gp tp t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c s2 s4 s5 s6 s7 s8 s9
             s10 s11 t3c t4c t5c t6c x480 Fc fcc m2 N P B (addr p) (s_level (p_set pl)));
      first [exact X480'| exact MI2| (rewrite HFP; exact (proj1 LVC))| lia]. }
  intros ms5 (m3 & -> & DL3 & MU3 & WM3 & MI3).
  assert (HB3 : hb c s00 m00 sp0 tp lo pl P N rest sv [(p, B)] s2' m3).
  { eapply (hb_write addr env frame client LAWS);
      [exact HB2| exact MU3| exact WM3| exact MI3| lia| lia| lia| lia| lia| exact LEN|].
    constructor; [cbn; lia| constructor]. }
  (* the destination block as malloc left it: W2 wrote only destLen's cell, which lies above lo *)
  assert (DWR3 : wr_at psegs m3 (addr p) B) by (eapply wr_at_transport; [exact RWR| exact WM3]).
  assert (DBS3 : exists bs : list byte, Z.of_nat (length bs) = B /\ bytes_at psegs m3 (addr p) bs).
  { destruct RBS as (dbs & DBL & DBS). exists dbs. split; [exact DBL|].
    eapply bytes_at_transport; [exact DBS| exact MU3|].
    pose proof LAWS as LW3. destruct LW3 as (_ & _ & L_ssep3 & _).
    pose proof (proj1 (Forall_forall _ _) (L_ssep3 _ _ _ _ _ _ _ (proj1 HB2)) (addr p, addr p + B)
                  ltac:(unfold fp_of; cbn [map fst snd]; left; reflexivity)) as SS1.
    cbn [fst snd] in SS1. rewrite DBL. cbn [disjoint_from]. split; [lia| exact I]. }
  (* compress2 *)
  apply (implM_ebind e MON). eapply implM_mono.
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
  intros [cret cb] s3' ms6 POST.
  destruct POST as (t0d & t1d & t2d & a0d & a1d & a2d & a3d & a4d & a5d & a6d & a7d & t3d & t4d & t5d & t6d & Fd & fcd
                    & m4 & -> & FRM3 & ENV4 & FRAME4 & KEEP4 & (RC0 & RCOK & PWR4 & PBS4 & C2E)).
  cbv beta iota. apply (implM_mchk e MON). intros HC. subst cret. subst a0d.
  destruct (RCOK eq_refl) as (CBB & CBF & CBL & DL4). try unfold rlen in CBL.
  assert (HB4 : hb c s00 m00 sp0 tp lo pl P N rest sv [(p, B)] s3' m4).
  { eapply (hb_call addr env frame client LAWS L_fdrop L_fclient);
      [exact HB3| exact ENV0| exact FRAME4| exact ENV4| lia| lia| lia| lia| lia| exact LEN| |].
    - constructor; [cbn; lia| constructor].
    - intros a Ha Hn.
      assert (Hr : bv_unsigned fp + 592 <= a < bv_unsigned fp + 592 + 8).
      { destruct (Z_lt_le_dec a (bv_unsigned fp + 592)); destruct (Z_lt_le_dec a (bv_unsigned fp + 592 + 8));
          try lia; (exfalso; apply Hn; cbn [outside]; split; [lia| exact I]). }
      apply (rwc_rw m4 (bv_unsigned fp + 592) _ DL4). cbn [cells_size csize]. lia. }
  (* the scratch cells, carried to m4 *)
  assert (X464' : rw_cells psegs m4 (bv_unsigned fp + 584) [C8 x464]).
  { eapply (carry addr env frame client LAWS); [exact FRAME4| eapply rw_cells_transport; [eapply rwc_eq; [exact X464| lia]|
      exact MU3| exact WM3| (cbn; repeat split; lia)]| lia| (cbn; repeat split; lia)]. }
  assert (X472' : rw_cells psegs m4 (bv_unsigned fp + 456) [C8 x472]).
  { eapply (carry addr env frame client LAWS); [exact FRAME4| eapply rw_cells_transport; [eapply rwc_eq; [exact X472| lia]|
      exact MU3| exact WM3| (cbn; repeat split; lia)]| lia| (cbn; repeat split; lia)]. }
  assert (JKR' : rw_cells psegs m4 (bv_unsigned fp + 600) [CB 312 (firstn 312 (skipn 144 jk))]).
  { eapply (carry addr env frame client LAWS); [exact FRAME4| eapply rw_cells_transport; [eapply rwc_eq; [exact JKR| lia]|
      exact MU3| exact WM3| (cbn; repeat split; lia)]| lia| (cbn; repeat split; lia)]. }
  assert (JKS' : rw_cells psegs m4 (bv_unsigned fp + 464) [CB 120 (firstn 120 (skipn 8 jk))]).
  { eapply (carry addr env frame client LAWS); [exact FRAME4| eapply rw_cells_transport; [eapply rwc_eq; [exact JKS| lia]|
      exact MU3| exact WM3| (cbn; repeat split; lia)]| lia| (cbn; repeat split; lia)]. }
  rewrite ret_pc_even by (unfold UU_rt_entry_mem.lmu_ret_c2; first [lia| reflexivity]).
  (* W3: on to rt_xmalloc(len) *)
  pose proof UU_rt_entry_mem.lmu_w3_proof as W3. unfold UU_rt_entry_mem.lmu_w3_stmt in W3.
  eapply implM_evt.
  { apply (W3 (wz UU_rt_entry_mem.lmu_ret_c2) fp gp tp t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d (wz (addr p)) (wz B)
             s4 s5 s6 s7 s8 s9 s10 s11 t3d t4d t5d t6d Fd fcd m4 N P); unfold RT_INPUT_CAP in SMALL; lia. }
  intros ms7 ->.
  apply (xmalloc_hb _ _ c s00 m00 sp0 gp tp lo pl P N rest sv [(p, B)] s3' m4 N UU_rt_entry_mem.lmu_ret_m2 t0d t1d t2d
           (wz N) (wz P) a1d a2d a3d a4d a5d a6d a7d (wz (addr p)) (wz B) s4 s5 s6 s7 s8 s9 s10 s11 t3d t4d t5d t6d Fd fcd);
    [exact HB4| exact ENV0| exact FRM3| exact AL| lia| exact L1| exact L2| lia| lia| lia| exact LEN|
     exact (proj1 (CS RCMalloc))| exact (proj2 (CS RCMalloc))| unfold RT_INPUT_CAP in SMALL; lia|
     unfold UU_rt_entry_mem.lmu_ret_m2; lia| unfold UU_rt_entry_mem.lmu_ret_m2; reflexivity|].
  intros q s4' m5 t0e t1e t2e a1e a2e a3e a4e a5e a6e a7e t3e t4e t5e t6e Fe fce HB5 FRM4 KEEP5 AG5 RQP RQAL RQB RQW
    RQS RQD.
  fold fp in AG5 |- *.
  set (n' := if N =? 0 then 1 else N) in *.
  assert (N'R : 0 < n' < 2 ^ 32) by (unfold n'; destruct (Z.eqb_spec N 0); unfold RT_INPUT_CAP in SMALL; lia).
  assert (C464 : rw_cells psegs m5 (bv_unsigned fp + 456)
                  [C8 x472; CB 120 (firstn 120 (skipn 8 jk)); C8 x464; C8 (wz (Z.of_nat (length cb)))]).
  { change [C8 x472; CB 120 (firstn 120 (skipn 8 jk)); C8 x464; C8 (wz (Z.of_nat (length cb)))]
      with ([C8 x472] ++ [CB 120 (firstn 120 (skipn 8 jk))] ++ [C8 x464] ++ [C8 (wz (Z.of_nat (length cb)))]).
    apply (rwc_join _ _ (bv_unsigned fp + 464)); [apply AG5; [lia| exact X472']| |cbn; lia].
    apply (rwc_join _ _ (bv_unsigned fp + 584)); [apply AG5; [lia| exact JKS']| |cbn; lia].
    apply (rwc_join _ _ (bv_unsigned fp + 592)); [apply AG5; [lia| exact X464']| |cbn; lia].
    apply AG5; [lia| exact DL4]. }
  assert (JKR5 : rw_cells psegs m5 (bv_unsigned fp + 600) [CB 312 (firstn 312 (skipn 144 jk))])
    by (apply AG5; [lia| exact JKR']).
  (* the compressed block, kept by rt_xmalloc *)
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
  (* W4: the lengths, on to uncompress2 *)
  pose proof (L_mi _ _ _ _ _ _ _ (proj1 HB5)) as MI5.
  pose proof UU_rt_entry_mem.lmu_w4_proof as W4. unfold UU_rt_entry_mem.lmu_w4_stmt in W4.
  eapply implM_evt.
  { apply (W4 (wz UU_rt_entry_mem.lmu_ret_m2) fp gp tp t0e t1e t2e a1e a2e a3e a4e a5e a6e a7e (wz B)
             s4 s5 s6 s7 s8 s9 s10 s11 t3e t4e t5e t6e x464 x472 Fe fce m5 N P (addr p) (addr q)
             (Z.of_nat (length cb)) (firstn 120 (skipn 8 jk)));
      first [exact C464| exact MI5| (unfold RT_INPUT_CAP in SMALL; lia)]. }
  intros ms9 (m6 & -> & C464' & MU6 & WM6 & MI6).
  assert (HB6 : hb c s00 m00 sp0 tp lo pl P N rest sv [(q, n'); (p, B)] s4' m6).
  { eapply (hb_write addr env frame client LAWS);
      [exact HB5| exact MU6| exact WM6| exact MI6| lia| lia| lia| lia| lia| exact LEN|].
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
          ++ [C8 (wz (Z.of_nat (length cb)))]) in C464'.
  apply rwc_app in C464'. destruct C464' as [CN C464'']. apply rwc_app in C464''. destruct C464'' as [CJ C464'''].
  apply rwc_app in C464'''. destruct C464''' as [CA0 CC].
  cbn [cells_size csize] in CJ, CA0, CC.
  assert (CN' : rw_cells psegs m6 (bv_unsigned fp + 456) [C8 (wz N)]) by (eapply rwc_eq; [exact CN| lia]).
  assert (CJ' : rw_cells psegs m6 (bv_unsigned fp + 464) [CB 120 (firstn 120 (skipn 8 jk))])
    by (eapply rwc_eq; [exact CJ| lia]).
  assert (CA : rw_cells psegs m6 (bv_unsigned fp + 584) [C8 (wz (Z.of_nat (length cb)))])
    by (eapply rwc_eq; [exact CA0| lia]).
  assert (CC' : rw_cells psegs m6 (bv_unsigned fp + 592) [C8 (wz (Z.of_nat (length cb)))])
    by (eapply rwc_eq; [exact CC| lia]).
  (* uncompress2 *)
  apply (implM_ebind e MON). eapply implM_mono.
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
      split; [exact (conj QWR6 QBS6)|]. split; [exact (conj PWR6 PBS6)|].
      (* G380 route (E): at N = 0 the source is compress2 of the empty input (compress2's post, C2E) *)
      intros HN0. apply C2E; [reflexivity|]. apply length_zero_iff_nil. rewrite length_map. lia.
    - pose proof (CS RCUncompress2). lia.
    - exact FAL.
    - exact FRM4. }
  intros [[uret outb] slen] s5' ms10 POST.
  destruct POST as (t0f & t1f & t2f & a0f & a1f & a2f & a3f & a4f & a5f & a6f & a7f & t3f & t4f & t5f & t6f & Ff & fcf
                    & m7 & -> & FRM5 & ENV6 & FRAME6 & KEEP6 & (RU0 & RUOK)).
  cbv beta iota. apply (implM_mchk e MON). intros HU. subst uret. subst a0f.
  destruct (RUOK eq_refl) as (OB & OBF & OBL & DL1 & DL2).
  destruct ((rlen outb =? N) && (slen =? rlen cb)) eqn:CHK; cbn [negb]; [| apply (implM_eabort e MON)].
  apply andb_prop in CHK. destruct CHK as [CK1 CK2]. apply Z.eqb_eq in CK1. apply Z.eqb_eq in CK2.
  unfold rlen in CK1, CK2.
  assert (HB7 : hb c s00 m00 sp0 tp lo pl P N rest sv [(q, n'); (p, B)] s5' m7).
  { eapply (hb_call addr env frame client LAWS L_fdrop L_fclient);
      [exact HB6| exact ENV0| exact FRAME6| exact ENV6| lia| lia| lia| lia| lia| exact LEN| |].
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
  { eapply (carry addr env frame client LAWS); [exact FRAME6| exact CC'| lia| (cbn; repeat split; lia)]. }
  assert (JKR7 : rw_cells psegs m7 (bv_unsigned fp + 600) [CB 312 (firstn 312 (skipn 144 jk))])
    by (eapply (carry addr env frame client LAWS); [exact FRAME6| exact JKR6| lia| (cbn; repeat split; lia)]).
  assert (JKS7 : rw_cells psegs m7 (bv_unsigned fp + 464) [CB 120 (firstn 120 (skipn 8 jk))])
    by (eapply (carry addr env frame client LAWS); [exact FRAME6| exact CJ'| lia| (cbn; repeat split; lia)]).
  assert (L7 : rw_cells psegs m7 (bv_unsigned fp + 456)
                 [C8 (wz N); CB 120 (firstn 120 (skipn 8 jk)); C8 (wz (Z.of_nat (length cb)));
                  C8 (wz (Z.of_nat (length cb)))]).
  { change [C8 (wz N); CB 120 (firstn 120 (skipn 8 jk)); C8 (wz (Z.of_nat (length cb)));
            C8 (wz (Z.of_nat (length cb)))]
      with ([C8 (wz N)] ++ [CB 120 (firstn 120 (skipn 8 jk))] ++ [C8 (wz (Z.of_nat (length cb)))]
            ++ [C8 (wz (Z.of_nat (length cb)))]).
    apply (rwc_join _ _ (bv_unsigned fp + 464)); [rewrite <- CK1; exact DL1| |cbn; lia].
    apply (rwc_join _ _ (bv_unsigned fp + 584)); [exact JKS7| |cbn; lia].
    apply (rwc_join _ _ (bv_unsigned fp + 592)); [rewrite <- CK2; exact DL2| exact CC7| cbn; lia]. }
  rewrite ret_pc_even by (unfold UU_rt_entry_mem.lmu_ret_u2; first [lia| reflexivity]).
  (* the two frees and the walk to run_init, shared by both branches below *)
  assert (TAIL : forall (t0x t1x t2x a1x a2x a3x a4x a5x a6x a7x t3x t4x t5x t6x : word) (Fx : bvmap 5 word) (fcx : bv 32)
            (mx : mem) (sx : St) (v464 v472 v480 : word),
            hb c s00 m00 sp0 tp lo pl P N rest sv [(q, n'); (p, B)] sx mx -> frm0 fcx ->
            rw_cells psegs mx (bv_unsigned fp + 456) [C8 v472; CB 120 (firstn 120 (skipn 8 jk)); C8 v464; C8 v480] ->
            rw_cells psegs mx (bv_unsigned fp + 600) [CB 312 (firstn 312 (skipn 144 jk))] ->
            implM psegs (e_bind e (e_free e q) (fun _ => e_free e p)) sx
              (fun _ s' ms' => evt psegs (ri_preU c s00 m00 sp0 gp tp lo pl P N rest sv s4 s5 s6 s7 s8 s9 s10 s11 s') ms')
              (MS (mkR (wz UU_rt_entry_mem.lmu_ret_f1) fp gp tp t0x t1x t2x (wz N) (wz P) (wz (addr q))
                       a1x a2x a3x a4x a5x a6x a7x (wz (addr p)) (wz (addr q)) s4 s5 s6 s7 s8 s9 s10 s11
                       t3x t4x t5x t6x)
                  Fx (wz rtu_free) fcx None mx (seg_rom psegs))).
  { intros until v480. intros HBx FRMx LX JX.
    apply (implM_ebind e MON). eapply implM_mono.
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
    { eapply (hb_call addr env frame client LAWS L_fdrop L_fclient);
        [exact HBx| exact ENV0| exact FRAMEy| exact ENVy| lia| lia| lia| lia| lia| exact LEN| constructor|].
      intros a Ha Hn. exfalso. apply Hn. exact I. }
    assert (LY : rw_cells psegs my (bv_unsigned fp + 456) [C8 v472; CB 120 (firstn 120 (skipn 8 jk)); C8 v464; C8 v480])
      by (eapply (carry addr env frame client LAWS); [exact FRAMEy| exact LX| lia| exact I]).
    assert (JY : rw_cells psegs my (bv_unsigned fp + 600) [CB 312 (firstn 312 (skipn 144 jk))])
      by (eapply (carry addr env frame client LAWS); [exact FRAMEy| exact JX| lia| exact I]).
    rewrite ret_pc_even by (unfold UU_rt_entry_mem.lmu_ret_f1; first [lia| reflexivity]).
    pose proof UU_rt_entry_mem.lmu_w7_proof as W7. unfold UU_rt_entry_mem.lmu_w7_stmt in W7.
    eapply implM_evt.
    { apply (W7 (wz UU_rt_entry_mem.lmu_ret_f1) fp gp tp t0y t1y t2y (wz N) (wz P) a0y a1y a2y a3y a4y a5y a6y a7y
               (wz (addr q)) s4 s5 s6 s7 s8 s9 s10 s11 t3y t4y t5y t6y Fy fcy my (addr p)). }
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
    { eapply (hb_call addr env frame client LAWS L_fdrop L_fclient);
        [exact HBy| exact ENV0| exact FRAMEz| exact ENVz| lia| lia| lia| lia| lia| exact LEN| constructor|].
      intros a Ha Hn. exfalso. apply Hn. exact I. }
    assert (LZ : rw_cells psegs mz (bv_unsigned fp + 456) [C8 v472; CB 120 (firstn 120 (skipn 8 jk)); C8 v464; C8 v480])
      by (eapply (carry addr env frame client LAWS); [exact FRAMEz| exact LY| lia| exact I]).
    assert (JZ : rw_cells psegs mz (bv_unsigned fp + 600) [CB 312 (firstn 312 (skipn 144 jk))])
      by (eapply (carry addr env frame client LAWS); [exact FRAMEz| exact JY| lia| exact I]).
    rewrite ret_pc_even by (unfold UU_rt_entry_mem.lmu_ret_f2; first [lia| reflexivity]).
    pose proof UU_rt_entry_mem.lmu_w8_proof as W8. unfold UU_rt_entry_mem.lmu_w8_stmt in W8.
    eapply evt_mono.
    { apply (W8 (wz UU_rt_entry_mem.lmu_ret_f2) fp gp tp t0z t1z t2z (wz N) (wz P) a0z a1z a2z a3z a4z a5z a6z a7z
               (wz (addr p)) (wz (addr q)) s4 s5 s6 s7 s8 s9 s10 s11 t3z t4z t5z t6z Fz fcz mz P).
      - lia.
      - lia.
      - rewrite HFP. exact (proj1 (proj1 (proj1 (proj2 (proj2 (proj2 HBz)))))). }
    intros ms' ->.
    unfold ri_preU. cbv zeta. fold fp.
    exists t0z, t1z, t2z, a2z, a3z, a4z, a5z, a6z, a7z, (wz (addr p)), (wz (addr q)),
      t3z, t4z, t5z, t6z, Fz, fcz, mz.
    split; [reflexivity|]. split; [exact FRMz|]. split; [exact HBz|].
    exists (cells_bytes [C8 v472; CB 120 (firstn 120 (skipn 8 jk)); C8 v464; C8 v480; CB 312 (firstn 312 (skipn 144 jk))]).
    apply (rw_cells_merge psegs mz (bv_unsigned fp + 456) []
             [C8 v472; CB 120 (firstn 120 (skipn 8 jk)); C8 v464; C8 v480; CB 312 (firstn 312 (skipn 144 jk))] []).
    change ([] ++ [C8 v472; CB 120 (firstn 120 (skipn 8 jk)); C8 v464; C8 v480; CB 312 (firstn 312 (skipn 144 jk))] ++ [])
      with ([C8 v472; CB 120 (firstn 120 (skipn 8 jk)); C8 v464; C8 v480] ++ [CB 312 (firstn 312 (skipn 144 jk))]).
    apply (rwc_join _ _ (bv_unsigned fp + 600)); [exact LZ| exact JZ| cbn; lia]. }
  destruct (Z.eqb_spec N 0) as [HN0|HN0].
  - (* no data: nothing to compare (W5z) *)
    cbn [orb negb].
    clear LD CK1. subst N.
    pose proof UU_rt_entry_mem.lmu_w5z_proof as W5Z. unfold UU_rt_entry_mem.lmu_w5z_stmt in W5Z.
    eapply implM_evt.
    { apply (W5Z (wz UU_rt_entry_mem.lmu_ret_u2) fp gp tp t0f t1f t2f a1f a2f a3f a4f a5f a6f a7f (wz (addr p))
               s4 s5 s6 s7 s8 s9 s10 s11 t3f t4f t5f t6f Ff fcf m7 P (addr q) (Z.of_nat (length cb)) (firstn 120 (skipn 8 jk)));
        first [exact (proj1 L7)| lia]. }
    intros ms11 ->.
    eapply TAIL; [exact HB7| exact FRM5| exact L7| exact JKR7].
  - (* compare the round trip with the data (W5c, memcmp, W6) *)
    cbn [orb].
    destruct (leqb outb (map (fun b => bv_unsigned b) rest)) eqn:LQ; cbn [negb]; [| apply (implM_eabort e MON)].
    unfold leqb in LQ. destruct (list_eq_dec Z.eq_dec outb (map (fun b => bv_unsigned b) rest)) as [EQ|NE];
      [| discriminate].
    pose proof UU_rt_entry_mem.lmu_w5c_proof as W5C. unfold UU_rt_entry_mem.lmu_w5c_stmt in W5C.
    eapply implM_evt.
    { apply (W5C (wz UU_rt_entry_mem.lmu_ret_u2) fp gp tp t0f t1f t2f a1f a2f a3f a4f a5f a6f a7f (wz (addr p))
               s4 s5 s6 s7 s8 s9 s10 s11 t3f t4f t5f t6f Ff fcf m7 N P (addr q) (Z.of_nat (length cb)) (firstn 120 (skipn 8 jk)));
        first [exact (proj1 L7)| (unfold RT_INPUT_CAP in SMALL; lia)]. }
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
    { eapply (hb_call addr env frame client LAWS L_fdrop L_fclient);
        [exact HB7| exact ENV0| exact FRAMEg| exact ENVg| lia| lia| lia| lia| lia| exact LEN| constructor|].
      intros a Ha Hn. exfalso. apply Hn. exact I. }
    assert (L8 : rw_cells psegs m8 (bv_unsigned fp + 456)
                   [C8 (wz N); CB 120 (firstn 120 (skipn 8 jk)); C8 (wz (Z.of_nat (length cb)));
                    C8 (wz (Z.of_nat (length cb)))])
      by (eapply (carry addr env frame client LAWS); [exact FRAMEg| exact L7| lia| exact I]).
    assert (J8 : rw_cells psegs m8 (bv_unsigned fp + 600) [CB 312 (firstn 312 (skipn 144 jk))])
      by (eapply (carry addr env frame client LAWS); [exact FRAMEg| exact JKR7| lia| exact I]).
    rewrite ret_pc_even by (unfold UU_rt_entry_mem.lmu_ret_mc; first [lia| reflexivity]).
    pose proof UU_rt_entry_mem.lmu_w6_proof as W6. unfold UU_rt_entry_mem.lmu_w6_stmt in W6.
    eapply implM_evt.
    { apply (W6 (wz UU_rt_entry_mem.lmu_ret_mc) fp gp tp t0g t1g t2g a1g a2g a3g a4g a5g a6g a7g (wz (addr p))
               s4 s5 s6 s7 s8 s9 s10 s11 t3g t4g t5g t6g Fg fcg m8 N P (addr q)). }
    intros ms13 ->.
    eapply TAIL; [exact HB8| exact FRMg| exact L8| exact J8].
Qed.

(** ** The whole-file pass: from the mode dispatch in whole-file mode (UU_rt_plan_chain's [plan_postU] facts),
    [moneshot] then any continuation that run_init's call refines *)
Theorem m2u_whole : forall {Bt : Type} (K : @M St Bt) (Q : Bt -> St -> machine_state -> Prop)
    (c : Cl) (s00 : St) (m00 : mem) (sp0 gp tp : word) (lo : Z) (pl : rt_plan) (P N : Z)
    (rest : list byte) (sv : list cell)
    (t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (Fr : bvmap 5 word) (fc : bv 32) (m : mem),
  let fp := wz (bv_unsigned sp0 - 1008) in
  env c s00 m00 [] sp0 tp lo -> frm0 fc -> bv_unsigned sp0 mod 16 = 0 ->
  0 <= lo -> lo + 48 <= bv_unsigned fp -> bv_unsigned fp + 1008 = bv_unsigned sp0 ->
  (forall k, 0 <= cstk k /\ lo + 16 + cstk k <= bv_unsigned fp) ->
  rw_cells psegs m (bv_unsigned fp) [C8 (wz P)] ->
  rw_cells psegs m (bv_unsigned fp + 440) [C8 (wz (P + N)); C8 (wz 0)] ->
  ro_cells psegs m P (map C1 rest) -> length rest = Z.to_nat N -> 0 < P -> 0 <= N -> P + N + 8 <= lo ->
  plan_cellsU m (bv_unsigned fp + 8) pl -> p_file pl = false -> -1 <= s_level (p_set pl) <= 9 ->
  (exists jk : list byte, rw_cells psegs m (bv_unsigned fp + 456) [CB 456 jk]) ->
  rw_cells psegs m (bv_unsigned fp + 912) sv ->
  munch [(bv_unsigned fp - 48, bv_unsigned fp + 1008)] m00 m -> wmono psegs m00 m -> mem_inv psegs m ->
  client c s00 sp0 P N ->
  (forall s' ms', ri_preU c s00 m00 sp0 gp tp lo pl P N rest sv s4 s5 s6 s7 s8 s9 s10 s11 s' ms' ->
     implM psegs K s' Q ms') ->
  implM psegs (e_bind e (moneshot e z pl (map (fun b => bv_unsigned b) rest)) (fun _ => K)) s00 Q
    (MS (mkR (wz UU_rt_entry_plan.lfu_ret_take) fp gp tp t0 t1 t2 s0 s1 (wz N) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        Fr (wz UU_rt_entry_plan.lfu_ret_take) fc None m (seg_rom psegs)).
Proof using St ptr Cl e z addr env frame client cstk LAWS MON L_fdrop L_fclient L_cmono BOUND MALLOC FREE COMPRESS2 UNCOMPRESS2 L_cframe MEMCMP.
  intros Bt K Q c s00 m00 sp0 gp tp lo pl P N rest sv t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 Fr fc m fp ENV0 FRM AL L0 L1 L2 CS OUT CUR DAT LEN HP HN HPN PLC PF LVR JK SV MU WM MI CLI KH.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (HFP : bv_unsigned fp = bv_unsigned sp0 - 1008) by lia.
  pose proof LAWS as LW. destruct LW as (L_mi & L_stk & _ & _ & L_own & _).
  assert (SUB : sub_fp [(bv_unsigned fp - 48, bv_unsigned fp + 1008)] [(lo, bv_unsigned sp0)]).
  { intros x Hx. cbn [outside] in *. split; [lia| exact I]. }
  destruct (L_own c s00 m00 m [] sp0 tp lo ENV0 ltac:(eapply munch_weaken; [exact SUB| exact MU]) WM MI) as [ENV1 FR1].
  assert (HB0 : hb c s00 m00 sp0 tp lo pl P N rest sv [] s00 m).
  { pose proof (L_stk _ _ _ _ _ _ _ ENV1) as (S0 & S1 & S2).
    unfold RtM2UWholeKit.hb. rewrite <- HFP. split; [exact ENV1|]. split; [exact FR1|]. split; [exact PLC|].
    split; [split; [exact OUT| exact CUR]|]. split; [exact DAT|]. split; [exact CLI|]. split; [exact SV|].
    split; [lia|]. split; [lia|]. intros a Ha. apply S2. lia. }
  destruct (Z_le_gt_dec N RT_INPUT_CAP) as [SM|BG].
  - apply (implM_ebind e MON). eapply implM_mono.
    + exact (m2w_smallU c s00 m00 sp0 gp tp lo pl P N rest sv t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
               s9 s10 s11 t3 t4 t5 t6 Fr fc m ENV0 FRM AL L0 L1 L2 CS HB0 LEN HP HN HPN PF LVR JK SM).
    + intros [] s' ms' H. eapply implM_evt; [exact H| exact (KH s')].
  - exact (m2w_bigU K Q c s00 m00 sp0 gp tp lo pl P N rest sv t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
             s9 s10 s11 t3 t4 t5 t6 Fr fc m HB0 FRM L0 L1 L2 LEN HP HN HPN PF JK ltac:(lia) KH).
Qed.

End WholeU.
