(** * ZL2W.RtM2IcFA — (g-residue,           ;       's ASan composition): inflate_call's contract in streaming-file
      mode on the round-trip ASan image (RtM2ICGenDefsA's [ic_gen_specA] at M2-file's comparison invariant on this
      image: [es_relA] at MFile /\ [fcmpA]; no client ranges read; ebuf the one owned block written).  RtM2IcF's proof
      (      ), re-cut over UA_inflate_call's walks (s1 as UA_ic_s1w; s2f0, s2fr, s2fc, s4n, s4p, s5r, s5c) and the ASan
      contracts of inflate (RtM2ZDefsA), memcmp (RtM2DefsA) and read (RtM2FileDefsA), on statement layer r3 (RtM2ShA).
      The prefix up to inflate's return is RtM2IcWA's.
    - The run and the plan may lie in a fake frame below lo (r3): their cells pass a call by the client law
      ([agree_outK] over the kept region [kreg]), their placement is RtM2ShA.rlp, and the shadow facts the walks read
      ([ica_far]) come from LA5.
    - s2fr / s2fc write inflate_call's own frame slot (sp1, sp1 + 8): that step is taken at the entry sp (env popped
      by ret_env, the slot then free stack), so the composed frame is at sp; the expect loop's frame is carried at sp. *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Arr Bytes FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs plain_halts.Gz.GzRel plain_halts.Gz.GzContracts plain_halts.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.GzP.GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtImageA RtKitA U_rt_settings_decode RtM2Defs RtM2MemDefs
  RtM2Run RtM2ZDefs RtM2ShA RtM2KitA RtM2DefsA RtM2MemDefsA RtM2ZDefsA RtM2CoreA RtM2KitA2 RtM2KitA3 RtM2RunInitA
  RtM2RunA RtM2ICGenDefsA RtM2FileDefs RtM2FileDefsA RtM2IcWA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require U_inflate_call U_rt_plan_chain UA_inflate_call UA_ic_s1w.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageA.rta_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** ** RtM2IcF's file-mode cells, on this image *)
Local Ltac sp_c1 :=
  repeat match goal with
         | H : _ \/ _ |- _ => clear H
         | H : ~ _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         end.
Local Ltac sp_c2 :=
  repeat match goal with
         | H : _ <> _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         | H : _ = _ \/ _ |- _ => clear H
         | H : _ \/ _ = _ |- _ => clear H
         end.
Local Ltac sp_on := idtac.
Local Ltac sp_lib :=
  first [ zify_prune; (first [ zify_noeuclid; Z.euclidean_division_equations_cleanup; (xlia zchecker) | Zify.zify; (xlia zchecker) ]) | Zify.zify; (xlia zchecker) ].
Local Ltac Lia.lia ::=
  first [ solve [ sp_on; sp_c1; sp_lib ]
        | solve [ sp_on; sp_c2; sp_lib ]
        | sp_lib ].
Lemma esf_splitA : forall m R (a b c : word) (d : word),
  rw_cells psegs m (R + 264) [C8 a; C8 b; C8 c; C4 d] ->
  rw_cells psegs m (R + 264) [C8 a; C8 b] /\ rw_cells psegs m (R + 280) [C8 c] /\ rw_cells psegs m (R + 288) [C4 d].
Proof.
  intros m R a b c d H.
  assert (H' : rw_cells psegs m (R + 264) ([C8 a; C8 b] ++ [C8 c] ++ [C4 d])) by exact H.
  apply rwc_app in H'. destruct H' as [H1 H']. apply rwc_app in H'. destruct H' as [H2 H3].
  cbn [cells_size csize] in *.
  split; [exact H1|]. split; [eapply rwc_eq; [exact H2| lia]| eapply rwc_eq; [exact H3| lia]].
Qed.

Lemma esf_joinA : forall m R (a b c : word) (d : word),
  rw_cells psegs m (R + 264) [C8 a; C8 b] -> rw_cells psegs m (R + 280) [C8 c] -> rw_cells psegs m (R + 288) [C4 d] ->
  rw_cells psegs m (R + 264) [C8 a; C8 b; C8 c; C4 d].
Proof.
  intros m R a b c d H1 H2 H3.
  exact (rwc_join _ _ _ _ _ H1 (rwc_join _ _ _ _ _ H2 H3 ltac:(cbn [cells_size csize]; lia))
           ltac:(cbn [cells_size csize]; lia)).
Qed.

Lemma ebf_splitA : forall m R (a b c : word),
  rw_cells psegs m (R + 296) [C8 a; C8 b; C8 c] ->
  rw_cells psegs m (R + 296) [C8 a] /\ rw_cells psegs m (R + 304) [C8 b; C8 c].
Proof.
  intros m R a b c H.
  assert (H' : rw_cells psegs m (R + 296) ([C8 a] ++ [C8 b; C8 c])) by exact H.
  apply rwc_app in H'. destruct H' as [H1 H2]. cbn [cells_size csize] in *.
  split; [exact H1| eapply rwc_eq; [exact H2| lia]].
Qed.

Lemma ebf_joinA : forall m R (a b c : word),
  rw_cells psegs m (R + 296) [C8 a] -> rw_cells psegs m (R + 304) [C8 b; C8 c] ->
  rw_cells psegs m (R + 296) [C8 a; C8 b; C8 c].
Proof. intros m R a b c H1 H2. exact (rwc_join _ _ _ _ _ H1 H2 ltac:(cbn [cells_size csize]; lia)). Qed.

Lemma eho_splitA : forall m R (b c : word),
  rw_cells psegs m (R + 304) [C8 b; C8 c] -> rw_cells psegs m (R + 304) [C8 b] /\ rw_cells psegs m (R + 312) [C8 c].
Proof.
  intros m R b c H.
  assert (H' : rw_cells psegs m (R + 304) ([C8 b] ++ [C8 c])) by exact H.
  apply rwc_app in H'. destruct H' as [H1 H2]. cbn [cells_size csize] in *.
  split; [exact H1| eapply rwc_eq; [exact H2| lia]].
Qed.

Lemma eho_joinA : forall m R (b c : word),
  rw_cells psegs m (R + 304) [C8 b] -> rw_cells psegs m (R + 312) [C8 c] -> rw_cells psegs m (R + 304) [C8 b; C8 c].
Proof. intros m R b c H1 H2. exact (rwc_join _ _ _ _ _ H1 H2 ltac:(cbn [cells_size csize]; lia)). Qed.

(** [agree_outK] at a smaller write list, and for read-only cells *)
Lemma ao_subK : forall W W' K (m m' : mem), agree_outK W K m m' ->
  (forall x, K x -> outside W' x -> outside W x) -> agree_outK W' K m m'.
Proof. intros W W' K m m' H S x HA Ho. apply H; [exact HA| apply S; [exact HA| exact Ho]]. Qed.

Lemma ao_carryK_roA : forall W K m m' B cs, agree_outK W K m m' -> ro_cells psegs m B cs ->
  (forall x, B <= x < B + Z.of_nat (cells_size cs) -> K x) ->
  disjoint_from W B (Z.of_nat (cells_size cs)) -> ro_cells psegs m' B cs.
Proof.
  intros W K m m' B cs AO [Hwf Hb] HK D. split; [exact Hwf|]. eapply bytes_at_agree; [exact Hb|].
  rewrite (cells_bytes_length cs Hwf). intros x Hx. apply AO; [apply HK; lia| eapply disjoint_outside; [exact D| exact Hx]].
Qed.

Lemma outside_app2A : forall (W1 W2 : list (Z * Z)) x, outside W1 x -> outside W2 x -> outside (W1 ++ W2) x.
Proof.
  induction W1 as [|[l h] W1 IH]; intros W2 x H1 H2; cbn in *; [exact H2|].
  destruct H1 as [H1a H1b]. split; [exact H1a| exact (IH W2 x H1b H2)].
Qed.

(** disjointness: plain, else with one placement (rlp) unfolded *)
Ltac djf := cbn [disjoint_from app cells_size csize zpub UA_inflate_call.ica_frame Z.of_nat]; repeat split;
  first [lia | match goal with H : rlp _ _ _ _ |- _ => let H2 := fresh in pose proof H as H2; unfold rlp in H2; lia end].
(** a shadow run apart from writes: at or above lo, or in the run (one far fact unfolded) *)
Ltac djsf := cbn [disjoint_from Z.of_nat]; repeat split;
  first [lia | exact I | match goal with H : UA_inflate_call.ica_far _ _ _ _ |- _ =>
                           let H2 := fresh in pose proof H as H2; unfold UA_inflate_call.ica_far in H2; lia end].
Ltac lzf := unfold rlen, RT_PIECE_MAX in *; lia.
Ltac fw1f := constructor; [right; constructor; cbn [fst snd]; lia| constructor].
Ltac hwtf := let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; cbn [outside] in Hx |- *; destruct Hx as (_ & ? & ? & _); repeat split; lia.
(** a cell list carried by an [agree_outK] lies in the kept region *)
Ltac ktacf := let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
  cbn [cells_size csize zpub UA_inflate_call.ica_frame] in Hx; unfold kreg; lia.

Local Ltac djf ::= cbn [disjoint_from app cells_size csize zpub UA_inflate_call.ica_frame Z.of_nat]; repeat split;
  first [ sp_on; match goal with H : rlp _ _ _ _ |- _ => let H2 := fresh in pose proof H as H2; unfold rlp in H2; solve [ clear - H2; sp_lib ] end
        | sp_on; match goal with H : rlp _ _ _ _ |- _ => let H2 := fresh in pose proof H as H2; unfold rlp in H2; solve [ revert H2; sp_c1; intro; sp_lib ] end
        | lia
        | match goal with H : rlp _ _ _ _ |- _ => let H2 := fresh in pose proof H as H2; unfold rlp in H2; lia end ].
Local Ltac djsf ::= cbn [disjoint_from Z.of_nat]; repeat split;
  first [ sp_on; match goal with H : UA_inflate_call.ica_far _ _ _ _ |- _ =>
            let H2 := fresh in pose proof H as H2; unfold UA_inflate_call.ica_far in H2; solve [ clear - H2; sp_lib ] end
        | sp_on; match goal with H : UA_inflate_call.ica_far _ _ _ _ |- _ =>
            let H2 := fresh in pose proof H as H2; unfold UA_inflate_call.ica_far in H2; solve [ revert H2; sp_c1; intro; sp_lib ] end
        | lia
        | exact I
        | match goal with H : UA_inflate_call.ica_far _ _ _ _ |- _ =>
            let H2 := fresh in pose proof H as H2; unfold UA_inflate_call.ica_far in H2; lia end ].
Section IcFA.
Context {St ptr Cl : Type}.
Variable e : rt_eff (@M St) ptr.
Variable z : rt_zc (@M St) ptr.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable cstk : rt_callee -> Z.
Variable zstk : rt_zcallee -> Z.
Variable fstk : rt_fcallee -> Z.
Variable dsr : zDS z -> mem -> Z -> Prop.
Variable isr : zIS z -> mem -> Z -> Prop.
Variable dsown : zDS z -> list (ptr * Z).
Variable isown : zIS z -> list (ptr * Z).
Hypothesis LAWS : env_laws psegs addr env frame client.
Hypothesis MON : rt_eff_spec_monad e.
Hypothesis DSR_K : forall ds m m' S, dsr ds m S -> keeps psegs ((S + 48, S + 112) :: fp_of addr (dsown ds)) m m' ->
  dsr ds m' S.
Hypothesis ISR_K : forall is m m' S, isr is m S -> keeps psegs ((S + 48, S + 112) :: fp_of addr (isown is)) m m' ->
  isr is m' S.
Hypothesis L_cmono : forall c s sp sp' a n,
  client c s sp a n -> bv_unsigned sp' <= bv_unsigned sp -> client c s sp' a n.
Hypothesis L_cstate : forall c s s' sp a n, client c s sp a n -> client c s' sp a n.
Hypothesis L_csub : forall c s sp A n A2 n2, client c s sp A n -> A <= A2 -> A2 + n2 <= A + n -> 0 <= n2 ->
  client c s sp A2 n2.
Hypothesis L_cwl : forall c s m m' O sp tp lo (Xc : list (Z * Z)),
  env c s m O sp tp lo -> Forall (fun iv => client c s sp (fst iv) (snd iv - fst iv)) Xc ->
  munch ((lo, bv_unsigned sp) :: Xc ++ fp_of addr O) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  env c s m' O sp tp lo /\ frame c s s m m' sp Xc.
(* r7 (g-residue       ): (R) is mirrored for cbuf / obuf (rcellsA's writability tail, inflate's (R') post).
   r8 (g-residue 19:xxZ): L_owr left this Section; ebuf's writability is threaded through the expect loop (fcmpA's at
   entry, read's post, the calls' keep lists), as the plain RtM2IcF's r4 *)
Hypothesis LSE : law_sha_env env.
Hypothesis LSF : law_sha_frame frame client.
Hypothesis LSO : law_sha_owned addr env.
Hypothesis LSP : law_sha_place env client.
Hypothesis LSA : law_sha_apart env client.
Hypothesis CLAWS : client_laws env frame client.
Hypothesis INFLATE : rta_inflate_spec z addr env frame client zstk isr isown.
Hypothesis MEMCMP : rta_memcmp_spec addr env frame cstk.
Hypothesis READ : rta_read_spec e addr env frame fstk.
Variable icstk : Z.
Hypothesis HIC : 0 <= zstk ZInflate /\ 0 <= cstk RCMemcmp /\ 0 <= fstk RFRead
  /\ 112 + zstk ZInflate <= icstk /\ 112 + cstk RCMemcmp <= icstk /\ 112 + fstk RFRead <= icstk.

Local Notation rcore := (rcore_cA z addr dsr isr).
Local Notation rown := (rown_c z dsown isown).

Lemma implM_mchk3FA : forall {B} rc (k : @M St B) s Q ms,
  (rc = 0 \/ rc = -5 \/ rc = 1 -> implM psegs k s Q ms) ->
  implM psegs (e_bind e (mchk e rc RZ_OK RZ_BUF_ERROR RZ_STREAM_END) (fun _ => k)) s Q ms.
Proof.
  intros B rc k s Q ms H. apply (implM_ebind e MON). unfold mchk, RZ_OK, RZ_BUF_ERROR, RZ_STREAM_END.
  destruct (Z.eqb_spec rc 0) as [->|N0]; cbn [orb].
  - apply (implM_eret e MON). apply evt_done. apply H. left. reflexivity.
  - destruct (Z.eqb_spec rc (-5)) as [->|N5]; cbn [orb].
    + apply (implM_eret e MON). apply evt_done. apply H. right. left. reflexivity.
    + destruct (Z.eqb_spec rc 1) as [->|N1]; cbn [orb].
      * apply (implM_eret e MON). apply evt_done. apply H. right. right. reflexivity.
      * apply (implM_eabort e MON).
Qed.

Lemma implM_eunrFA : forall {A} s (Q : A -> St -> machine_state -> Prop) ms, implM psegs (e_unr e) s Q ms.
Proof. intros A s Q ms. destruct MON as (_ & _ & EU & _). rewrite EU. apply implM_unr. Qed.

Lemma in_fp_not_outsideFA : forall (O : list (ptr * Z)) p n x, In (p, n) O -> addr p <= x < addr p + n ->
  ~ outside (fp_of addr O) x.
Proof.
  intros O p n x HI Hx Ho. apply (proj1 (outside_In _ x) Ho (addr p) (addr p + n)); [| exact Hx].
  unfold fp_of. apply in_map_iff. exists (p, n). split; [reflexivity| exact HI].
Qed.

Lemma apart_writesFA : forall c s m O sp tp lo (Xc W : list (Z * Z)),
  env c s m O sp tp lo -> Forall (fun iv => client c s sp (fst iv) (snd iv - fst iv)) Xc ->
  Forall (fun iv => (lo <= fst iv /\ snd iv <= bv_unsigned sp)
                    \/ Exists (fun cv => fst cv <= fst iv /\ snd iv <= snd cv) Xc) W ->
  apart_iv W (fp_of addr O).
Proof.
  intros c s m O sp tp lo Xc W EV HXc HW.
  pose proof LAWS as LW. destruct LW as (_ & _ & L_ssep & _ & _ & _ & _ & _ & _ & _ & _ & _ & L_csep & _).
  pose proof (L_ssep _ _ _ _ _ _ _ EV) as SS.
  unfold apart_iv. rewrite Forall_forall in HW |- *. intros [l h] Hin. specialize (HW _ Hin). cbn [fst snd] in HW.
  rewrite Forall_forall. intros [a b] Hab. cbn [fst snd].
  destruct HW as [HS | HX].
  - rewrite Forall_forall in SS. specialize (SS _ Hab). cbn [fst snd] in SS. lia.
  - apply Exists_exists in HX. destruct HX as ([el eh] & Hcv & Hc1 & Hc2). cbn [fst snd] in Hc1, Hc2.
    rewrite Forall_forall in HXc. specialize (HXc _ Hcv). cbn [fst snd] in HXc.
    pose proof (L_csep _ _ _ _ _ _ _ _ _ EV HXc) as CS. rewrite Forall_forall in CS. specialize (CS _ Hab).
    cbn [fst snd] in CS. lia.
Qed.

Lemma mset_es_sameA : forall (r : mrun z) es, m_es z r = es -> mset_es z r es = r.
Proof. intros [ds is din iin ik en es0 cb ob] es E. cbn in E. subst. reflexivity. Qed.

Lemma mset_es_twiceA : forall (r : mrun z) a b, mset_es z (mset_es z r a) b = mset_es z r b.
Proof. intros [ds is din iin ik en es0 cb ob] a b. reflexivity. Qed.

(** RtMProg's expect loop, one round at a time *)
Lemma mexpect_file_readA : forall f (r : mrun z) fd' eb' q, q <> [] -> m_es z r = MFile fd' eb' [] ->
  mexpect_file e z (S f) r q =
  e_bind e (e_read e fd' eb' (Z.min (rlen q) RT_PIECE_MAX))
    (fun got => match got with
                | None => e_ret e (false, r)
                | Some bs => if rlen bs =? 0 then e_abort e else mexpect_file e z f (mset_es z r (MFile fd' eb' bs)) q
                end).
Proof. intros f r fd' eb' q HQ HE. destruct q as [|q0 q1]; [contradiction|]. cbn [mexpect_file]. rewrite HE. reflexivity. Qed.

Lemma mexpect_file_cmpA : forall f (r : mrun z) fd' eb' buf q, q <> [] -> buf <> [] -> m_es z r = MFile fd' eb' buf ->
  mexpect_file e z (S f) r q =
  (if leqb (firstn (Nat.min (length buf) (length q)) q) (firstn (Nat.min (length buf) (length q)) buf)
   then mexpect_file e z f (mset_es z r (MFile fd' eb' (skipn (Nat.min (length buf) (length q)) buf)))
          (skipn (Nat.min (length buf) (length q)) q)
   else e_abort e).
Proof.
  intros f r fd' eb' buf q HQ HB HE. destruct q as [|q0 q1]; [contradiction|]. destruct buf as [|b0 b1]; [contradiction|].
  cbn [mexpect_file]. rewrite HE. reflexivity.
Qed.

Lemma mexpect_file_nilA : forall f (r : mrun z), mexpect_file e z (S f) r [] = e_ret e (true, r).
Proof. reflexivity. Qed.

Lemma mexpect_file_0A : forall (r : mrun z) q, mexpect_file e z 0 r q = e_unr e.
Proof. reflexivity. Qed.

(** ** The theorem *)
Theorem ic_fileA : forall (fd : Z) (eb : ptr),
  ic_gen_specA e z addr env frame client dsr isr dsown isown icstk
    (fun r s m R => es_relA addr (m_es z r) 0 m R /\ fcmpA z addr fd eb r s m R) [] [(eb, RT_PIECE_MAX)].
Proof.
  intros fd eb. unfold ic_gen_specA.
  intros Ok pl fuel r R PL MV ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 F fc m c s lo E PRE AL ALN FRM.
  destruct PRE as (A0 & A1 & RC & (ES & FC) & PC & POK & IFL & _ & _ & ME & (j320 & J) & (xmv & CMV)
                   & CLR & CLM & SPM & MVR & RR & MVP & PLR & APL & RM8 & ((_ & ZR) & (PM8 & ZP)) & CLP & ZMV & _).
  subst a0 a1.
  set (Ob := [(eb, RT_PIECE_MAX)] ++ Ok) in *.
  pose proof LAWS as LW.
  destruct LW as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono & L_above
                  & L_csep & L_cwrite).
  destruct HIC as (HZ1 & HZ2 & HZ3 & HB1 & HB2 & HB3).
  unfold RT_RUN in RR, APL, CLR, MVR.
  (* r3: the placements, folded (RtM2ShA.rlp) *)
  destruct MVR as (R0 & MV64 & MVR). change (rlp MV 4 R (R + 320)) in MVR.
  destruct MVP as [PL0 MVP]. change (rlp MV 4 PL (PL + 432)) in MVP.
  pose proof CLAWS as CLW. destruct CLW as (_ & CLK & LCS).
  pose proof (rlp_of env client _ _ _ _ _ _ _ R 320 LCS E CLR) as RLO.
  pose proof (rlp_of env client _ _ _ _ _ _ _ PL 432 LCS E CLP) as PLO.
  pose proof (L_stk _ _ _ _ _ _ _ E) as STK0. pose proof STK0 as (LO0 & _ & _).
  pose proof (bv_unsigned_in_range 64 sp) as SPRG. unfold bv_modulus in SPRG. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPRG.
  (* the ASan constants, and where the shadow of the run, the plan and *moved lies (LA1, LA4, LA5) *)
  destruct (LSE _ _ _ _ _ _ _ E) as ((SHC & _) & DYN).  (* r5: LA1 has no free-stack conjunct *)
  pose proof (sha_place_al env client _ _ _ _ _ _ _ R 320 LSP E CLR RM8 ltac:(lia)) as SRL.
  pose proof (sha_place_al env client _ _ _ _ _ _ _ PL 432 LSP E CLP PM8 ltac:(lia)) as SPLo.
  replace ((320 + 7) / 8) with 40 in SRL by reflexivity. replace ((432 + 7) / 8) with 54 in SPLo by reflexivity.
  pose proof (LSP _ _ _ _ _ _ _ MV 4 MV E CLM ltac:(lia)) as SMV.
  assert (SPLx : forall x, PL <= x < PL + 432 -> shad x < lo)
    by (intros x Hx; exact (LSP _ _ _ _ _ _ _ PL 432 x E CLP Hx)).
  assert (CM1x : client c s sp MV 1) by (eapply L_csub; [exact CLM| lia| lia| lia]).
  assert (FRR : UA_inflate_call.ica_far (shad R) 40 R 320).
  { pose proof (sha_apart_8 env client _ _ _ _ _ _ _ R 320 R 320 LSA E CLR RM8 ltac:(lia) ltac:(reflexivity) CLR
                  ltac:(lia)) as H.
    replace (320 / 8) with 40 in H by reflexivity. exact H. }
  assert (FRV : UA_inflate_call.ica_far (shad R) 40 MV 4).
  { pose proof (sha_apart_8 env client _ _ _ _ _ _ _ R 320 MV 4 LSA E CLR RM8 ltac:(lia) ltac:(reflexivity) CLM
                  ltac:(lia)) as H.
    replace (320 / 8) with 40 in H by reflexivity. exact H. }
  assert (FPR : UA_inflate_call.ica_far (shad PL) 54 R 320).
  { pose proof (sha_apart_8 env client _ _ _ _ _ _ _ PL 432 R 320 LSA E CLP PM8 ltac:(lia) ltac:(reflexivity) CLR
                  ltac:(lia)) as H.
    replace (432 / 8) with 54 in H by reflexivity. exact H. }
  assert (FMR : UA_inflate_call.ica_far (shad MV) 1 R 320)
    by exact (sha_apart_1 env client _ _ _ _ _ _ _ MV R 320 LSA E CM1x CLR ltac:(lia)).
  assert (FMM : UA_inflate_call.ica_far (shad MV) 1 MV 4)
    by exact (sha_apart_1 env client _ _ _ _ _ _ _ MV MV 4 LSA E CM1x CLM ltac:(lia)).
  set (sp1 := wz (bv_unsigned sp - 112)).
  assert (HS1 : bv_unsigned sp1 = bv_unsigned sp - 112) by (unfold sp1; apply unsigned_lit; lia).
  assert (AL1 : bv_unsigned sp1 mod 16 = 0) by (rewrite HS1; Z.div_mod_to_equations; lia).
  (* the run's pieces *)
  destruct RC as (RCL & DS & IS).
  destruct RCL as (C0 & (n1 & o1 & q1 & p1 & p1' & C1) & (nin & o2 & q2 & p2 & p2' & C2 & BIN & FIN & LIN) & C3
                   & RDIN & RIIN & BOK & WCB0 & WOB0).
  destruct FC as ((buf & EES) & EB0 & EB1 & EBW).
  pose proof ES as ES0. rewrite EES in ES0. cbn [es_relA] in ES0. destruct ES0 as (EH & ESC & ESE & ESB & REH & RFD).
  pose proof (zpub_readsA _ _ _ _ _ _ _ _ _ _ C2) as (AINC & _ & _).
  replace (R + 120 + 8) with (R + 128) in AINC by lia.
  destruct (zpub_splitA _ _ _ _ _ _ _ _ _ _ C2) as (Z2a & Z2b & Z2c).
  replace (R + 120 + 24) with (R + 144) in Z2b by lia. replace (R + 120 + 36) with (R + 156) in Z2c by lia.
  destruct (c3_splitA _ _ _ _ _ _ C3) as (CCB & COB & CIK & CEN).
  replace (R + 232 + 8) with (R + 240) in COB by lia. replace (R + 232 + 16) with (R + 248) in CIK by lia.
  replace (R + 232 + 24) with (R + 256) in CEN by lia.
  destruct (esf_splitA _ _ _ _ _ _ ESC) as (ESX & ESO & ESF).
  destruct (ebf_splitA _ _ _ _ _ ESE) as (ESEB & ESHO).
  destruct (istep_slotA m PL pl (m_ik z r) PC POK) as (SLO & SLF & SNI & (SIN & SOUT & SFL) & NIR).
  set (st := istep pl (m_ik z r)) in *.
  pose proof (istep_fl6A pl (m_ik z r) POK IFL) as FL6. fold st in FL6.
  pose proof (Z.mod_pos_bound (Z.of_nat (m_ik z r)) (2 ^ 64) ltac:(lia)) as IKM.
  assert (CIKw : rw_cells psegs m (R + 248) [C8 (wz (Z.of_nat (m_ik z r) mod 2 ^ 64))]) by (rewrite wz_mod; exact CIK).
  unfold bufs_ok, RT_PIECE_MAX in BOK.
  assert (PIN : exists P, rw_cells psegs m (R + 120) [C8 (wz P); C4 (wz (rlen (m_iin z r))); CB 4 p2;
                                                       C8 (wz (zc_itin z (m_is z r)))]
                  /\ bytes_at psegs m P (zbytes (m_iin z r)) /\ 0 <= P /\ P + rlen (m_iin z r) < 2 ^ 64
                  /\ ((m_iin z r = [] /\ P = 0)
                      \/ (addr (m_cbuf z r) <= P /\ P + rlen (m_iin z r) <= addr (m_cbuf z r) + 65536))).
  { destruct LIN as [[E0 N0]|[L1 U1]].
    - exists (nin mod 2 ^ 64). rewrite wz_mod. split; [exact Z2a|].
      pose proof (Z.mod_pos_bound nin (2 ^ 64) ltac:(lia)).
      rewrite E0. split; [apply bytes_at_nilA; lia|]. unfold rlen. cbn [length Z.of_nat].
      split; [lia|]. split; [lia| left; split; [reflexivity| rewrite N0; reflexivity]].
    - exists nin. split; [exact Z2a|]. split; [exact BIN|]. pose proof BIN as (B0 & _). unfold RT_PIECE_MAX in U1.
      split; [lia|]. split; [lia| right; lia]. }
  destruct PIN as (P & Z2a' & BIN' & P0 & P1 & PLOC).
  clear Z2a BIN LIN.
  (* segment 1 (at every 64-bit ik): the 112-byte frame; is.next_out = obuf, is.avail_out = st.out; ik++ *)
  assert (SHP : UA_inflate_call.ica_shP m lo R PL).
  { unfold UA_inflate_call.ica_shP, UA_inflate_call.ica_shR.
    split; [split; [exact RM8| split; [exact ZR| split; [lia| exact FRR]]]|].
    split; [exact PM8|]. split; [exact ZP|]. split; [lia| exact FPR]. }
  pose proof UA_ic_s1w.ica_s1w_proof as W1. unfold UA_ic_s1w.ica_s1w_stmt in W1.
  unfold minflate_call. cbv zeta. fold st.
  eapply implM_evt.
Local Ltac sp_on ::= fail.
  { apply (W1 ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             (wz o2) (wz q2) F fc m lo R PL MV (addr (m_obuf z r)) (Z.of_nat (m_ik z r) mod 2 ^ 64) (Z.of_nat (p_ni pl))
             (rlen (m_iin z r)) (st_in st) (st_out st) (st_flush st));
      [exact STK0| lia| exact DYN| exact SHC| lia| lia| lia| lia| exact SHP| exact (proj1 C0)| exact AINC
      | unfold rlen in RIIN |- *; lia| exact Z2b| exact (proj1 COB)| exact CIKw| lia| exact SNI| lia| exact SLO
      | exact SLF| lia| lia| lia| unfold rlp in RLO; lia| unfold rlp in PLO; lia| exact (L_mi _ _ _ _ _ _ _ E)]. }
Local Ltac sp_on ::= idtac.
  intros ms1 (jk & a2b & a3b & a4x & m1 & -> & FRC & STK1 & ZOUT & IK1w & MU1 & WM1 & MI1).
  assert (IK1 : rw_cells psegs m1 (R + 248) [C8 (wz (Z.of_nat (m_ik z r) + 1))]).
  { rewrite <- (wz_mod (Z.of_nat (m_ik z r) + 1)). rewrite <- Z.add_mod_idemp_l by lia. rewrite wz_mod. exact IK1w. }
  clear IK1w.
  fold sp1.
  assert (CL0 : Forall (fun iv => client c s sp (fst iv) (snd iv - fst iv)) [(R, R + 320)]).
  { constructor; [cbn [fst snd]; replace (R + 320 - R) with 320 by lia; exact CLR| constructor]. }
  assert (MU1' : munch ((lo, bv_unsigned sp) :: [(R, R + 320)] ++ fp_of addr (Ob ++ rown r)) m m1).
  { eapply munch_weaken; [| exact MU1]. intros x Hx. cbn [outside app] in *. destruct Hx as (Hx1 & Hx2 & _).
    split; [lia|]. split; [lia|]. split; [lia| exact I]. }
  destruct (L_cwl c s m m1 (Ob ++ rown r) sp tp lo [(R, R + 320)] E CL0 MU1' WM1 MI1) as [E1 FR1].
  assert (KM1 : keeps psegs (fp_of addr (Ob ++ rown r)) m m1).
  { eapply keeps_of_munch; [exact MU1| exact WM1|].
    eapply (apart_writesFA c s m _ sp tp lo [(R, R + 320)]); [exact E| exact CL0|].
    constructor; [left; cbn [fst snd]; lia|]. constructor; [right; constructor; cbn [fst snd]; lia|].
    constructor; [right; constructor; cbn [fst snd]; lia| constructor]. }
  (* the shadow past s1's stores (the frame at or above lo; the run's cells apart by LA5) *)
  assert (ZR1 : zshR psegs m1 R 40) by (eapply zshR_munch; [exact ZR| exact MU1| djsf]).
  assert (ZP1 : zshR psegs m1 PL 54) by (eapply zshR_munch; [exact ZP| exact MU1| djsf]).
  assert (ZMV1 : zshR psegs m1 MV 1) by (eapply zshR_munch; [exact ZMV| exact MU1| djsf]).
  assert (INO : forall q k, In (q, k) [(m_cbuf z r, RT_PIECE_MAX); (m_obuf z r, RT_PIECE_MAX)] -> In (q, k) (Ob ++ rown r)).
  { intros q k H. unfold rown_c. rewrite !in_app_iff. clear - H. cbn [In] in *. tauto. }
  assert (IS1 : isr (m_is z r) m1 (R + 120)).
  { eapply ISR_K; [exact IS|].
    change ((R + 120 + 48, R + 120 + 112) :: fp_of addr (isown (m_is z r)))
      with ([(R + 120 + 48, R + 120 + 112)] ++ fp_of addr (isown (m_is z r))).
    apply keeps_app.
    - apply keeps_of_eq. intros x Hx. apply not_outside1I in Hx. apply MU1. cbn [outside]. unfold rlp in RLO. repeat split; lia.
    - eapply keeps_incl; [exact KM1|]. unfold rown_c. rewrite !fp_of_appI. intros y Hy. rewrite !in_app_iff. clear - Hy; tauto. }
  assert (DS1 : dsr (m_ds z r) m1 (R + 8)).
  { eapply DSR_K; [exact DS|].
    change ((R + 8 + 48, R + 8 + 112) :: fp_of addr (dsown (m_ds z r)))
      with ([(R + 8 + 48, R + 8 + 112)] ++ fp_of addr (dsown (m_ds z r))).
    apply keeps_app.
    - apply keeps_of_eq. intros x Hx. apply not_outside1I in Hx. apply MU1. cbn [outside]. unfold rlp in RLO. repeat split; lia.
    - eapply keeps_incl; [exact KM1|]. unfold rown_c. rewrite !fp_of_appI. intros y Hy. rewrite !in_app_iff. clear - Hy; tauto. }
  assert (ZP1c : rw_cells psegs m1 (R + 120)
                  (zpub P (rlen (m_iin z r)) (zc_itin z (m_is z r)) (addr (m_obuf z r)) (st_out st)
                        (zc_itout z (m_is z r)) p2 p2')).
  { apply zpub_joinA.
    - eapply rw_cells_transport; [exact Z2a'| exact MU1| exact WM1| djf].
    - eapply rwc_eq; [exact ZOUT| lia].
    - eapply rwc_eq; [eapply rw_cells_transport; [exact Z2c| exact MU1| exact WM1| djf]| lia]. }
  assert (BIN1 : bytes_at psegs m1 P (zbytes (m_iin z r))).
  { destruct PLOC as [[E0 _]|[L1 U1]].
    - rewrite E0. apply bytes_at_nilA. unfold rlen in P1. rewrite E0 in P1. cbn [length Z.of_nat] in P1. lia.
    - eapply bytes_keepsA; [exact KM1| exact BIN'|]. intros x Hx. rewrite zbytes_lengthA in Hx.
      apply (in_fp_not_outsideFA _ (m_cbuf z r) RT_PIECE_MAX);
        [apply INO; left; reflexivity| unfold rlen, RT_PIECE_MAX in *; lia]. }
  (* inflate(&r->is, st.flush) at inflate_call's frame *)
  set (O1 := Ob ++ dsown (m_ds z r) ++ [(m_cbuf z r, RT_PIECE_MAX)]).
  assert (PIO : Permutation (Ob ++ rown r) ((O1 ++ (m_obuf z r, RT_PIECE_MAX) :: []) ++ isown (m_is z r))).
  { unfold O1, rown_c. rewrite <- !app_assoc. apply Permutation_app_head. apply Permutation_app_head.
    apply Permutation_sym.
    exact (Permutation_app_comm [(m_cbuf z r, RT_PIECE_MAX); (m_obuf z r, RT_PIECE_MAX)] (isown (m_is z r))). }
  pose proof (L_perm _ _ _ _ _ _ _ _ PIO E1) as E1i.
  assert (E1s : env c s m1 ((O1 ++ (m_obuf z r, RT_PIECE_MAX) :: []) ++ isown (m_is z r)) sp1 tp lo)
    by (eapply (call_env addr env frame client LAWS); [exact E1i| rewrite HS1; lia]).
  assert (CBIN : In (m_cbuf z r, RT_PIECE_MAX) ((O1 ++ (m_obuf z r, RT_PIECE_MAX) :: []) ++ isown (m_is z r))).
  { apply in_or_app. left. apply in_or_app. left. unfold O1. apply in_or_app. right. apply in_or_app. right.
    left. reflexivity. }
  assert (OBIN : In (m_obuf z r, RT_PIECE_MAX) ((O1 ++ (m_obuf z r, RT_PIECE_MAX) :: []) ++ isown (m_is z r))).
  { apply in_or_app. left. apply in_or_app. right. left. reflexivity. }
  (* r7 ((R) mirrored): the buffers' writability from the run's cells, not L_owr *)
  pose proof (wr_at_transport psegs m m1 _ _ WCB0 WM1) as WCB1.
  pose proof (wr_at_transport psegs m m1 _ _ WOB0 WM1) as WOB1.
  assert (WOB : wr_at psegs m1 (addr (m_obuf z r)) (st_out st))
    by (eapply wr_at_subA; [exact WOB1| unfold RT_PIECE_MAX in *; lia]).
  assert (CR1 : client c s sp1 R 320) by (eapply L_cmono; [exact CLR| lia]).
  assert (CP1 : client c s sp1 PL 432) by (eapply L_cmono; [exact CLP| lia]).
  assert (CM1 : client c s sp1 MV 4) by (eapply L_cmono; [exact CLM| lia]).
  assert (CRs : forall sq, client c sq sp1 R 320) by (intros sq; apply (L_cstate c s); exact CR1).
  assert (CPs : forall sq, client c sq sp1 PL 432) by (intros sq; apply (L_cstate c s); exact CP1).
  apply (implM_ebind e MON). eapply implM_mono.
  { apply (INFLATE O1 [] (m_obuf z r) RT_PIECE_MAX (m_is z r) (R + 120) P (addr (m_obuf z r)) (st_out st)
             (st_flush st) (m_iin z r) p2 p2').
    - eapply (call_env addr env frame client LAWS); [exact E1i| rewrite HS1; lia].
    - split; [reflexivity|]. split; [reflexivity|]. split; [exact IS1|]. split; [exact ZP1c|].
      split; [exact BIN1|]. split; [exact FIN|].
      split.
      { destruct PLOC as [[E0 _]|[L1 U1]]; [left; exact E0| right]. split.
        - exists (m_cbuf z r), RT_PIECE_MAX. split.
          + unfold O1. apply in_or_app. left. apply in_or_app. right. apply in_or_app. right. left. reflexivity.
          + unfold RT_PIECE_MAX. lia.
        - lia. }
      split; [lia|]. split; [unfold RT_PIECE_MAX; lia|]. split; [exact WOB|].
      split; [lia|]. split; [unfold rlen in RIIN |- *; lia|]. split; [lia|]. split; [lia|].
      split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
      split.
      { intros EI. destruct PLOC as [[_ P00]|[L1 U1]]; [left; exact P00| right].
        rewrite EI in U1. unfold rlen in U1. cbn [length Z.of_nat] in U1.
        split.
        - exists (m_cbuf z r), RT_PIECE_MAX. split.
          + unfold O1. apply in_or_app. left. apply in_or_app. right. apply in_or_app. right. left. reflexivity.
          + unfold RT_PIECE_MAX. lia.
        - unfold RT_PIECE_MAX in *. lia. }
      split; [split; [eapply L_csub; [eapply L_cmono; [eapply L_cstate; exact CLR| rewrite HS1; lia]| lia| lia| lia]|
                      rewrite Zplus_mod, RM8; reflexivity]|].
      split; [eapply acc_of_zshR; [exact RM8| lia| exact ZR1| lia| lia]|].
      split.
      + destruct PLOC as [[E0 _]|[L1 U1]].
        * rewrite E0. exact (acc_nil _ _).
        * eapply (acc_in_owned addr env _ _ _ _ _ _ _ (m_cbuf z r) RT_PIECE_MAX);
            [exact LSO| exact E1i| exact CBIN| lia| unfold rlen, RT_PIECE_MAX in *; lia].
      + split; [eapply (acc_in_owned addr env _ _ _ _ _ _ _ (m_obuf z r) RT_PIECE_MAX);
          [exact LSO| exact E1i| exact OBIN| lia| unfold RT_PIECE_MAX in *; lia]|].
        (* r7 ((R') mirrored): obuf, whole *)
        exact WOB1.
    - rewrite HS1. lia.
    - exact AL1.
    - exact FRM. }
  intros [[[rc is1] used] outb] st2 ms2 POST.
  destruct POST as (t0b & t1b & t2b & a0b & a1b & a2c & a3c & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & Fb & fcb
                    & m2 & -> & FRM2 & ENV2 & FRAME2 & KEEP2 & (A0I & IRR & IS2 & TI & TO & (p1n & p2n & ZP2) & OB2 & FOB
                    & USED & MADE & (j112 & CB2) & WOB2)).
  cbv beta in ENV2. cbn [fst snd] in ENV2. cbv beta iota. subst a0b. rewrite rwint_wzI.
  rewrite ret_pc_even by (unfold UA_inflate_call.ica_ret1; first [lia| reflexivity]).
  apply implM_mchk3FA. intros RC3.
  specialize (TO ltac:(clear - RC3; lia) ltac:(clear - RC3; lia) ltac:(clear - RC3; lia)).
  clear TI.
  cbv zeta.
  match goal with |- implM _ _ _ ?QQ _ => set (Qpost := QQ) end.
  apply (implM_ebind e MON). unfold mexpect. cbn [m_es]. rewrite EES. cbv beta iota.
  match goal with |- implM _ (mexpect_file _ _ _ ?rr _) _ _ _ => set (r1 := rr) end.
  match goal with |- implM _ _ _ ?QQ _ => set (Qx := QQ) end.
  set (moved := negb (rlen outb =? 0) || negb (used =? 0)) in *.
  set (O2 := (O1 ++ (m_obuf z r, RT_PIECE_MAX) :: []) ++ isown is1) in *.
  set (O2k := ((Ok ++ dsown (m_ds z r) ++ [(m_cbuf z r, RT_PIECE_MAX)]) ++ [(m_obuf z r, RT_PIECE_MAX)]) ++ isown is1).
  assert (EO2 : O2 = [] ++ (eb, RT_PIECE_MAX) :: O2k) by reflexivity.
  assert (ER1 : m_es z r1 = MFile fd eb buf) by reflexivity.
  (* the kept region of every agree_outK below: above inflate_call's sp, or in the run or the plan *)
  pose proof (ao_munchK _ (kreg (bv_unsigned sp1) R PL) _ _ MU1) as AO01.
  pose proof (ao_frameK addr env frame client LAWS _ _ _ _ _ _ _ R PL CLK FRAME2 (CRs _) (CPs _)) as AO12.
  rewrite HS1 in AO01, AO12.
  assert (PC1 : plan_cellsA m1 PL pl)
    by (eapply plan_cellsA_carry; [exact CLK| exact FR1| exact PC| exact CLP| cbn; repeat split; lia]).
  assert (PC2 : plan_cellsA m2 PL pl)
    by (eapply plan_cellsA_carry; [exact CLK| exact FRAME2| exact PC1| exact (CPs _)| cbn; repeat split; lia]).
  pose proof (ao_transK _ _ _ _ _ _ AO01 AO12) as AO02.
  set (Wl := [(R + 256, R + 260); (MV, MV + 4); (R + 304, R + 320); (bv_unsigned sp - 112, bv_unsigned sp - 112 + 8)]).
  (* the end of every path: back at the caller, the run as the model's next with the comparison source [buf'] *)
  assert (CLOSE : forall (go : bool) (buf' : list Z) (EH' : Z) (stF : St) (mF : mem)
                         (t0f t1f t2f a1f a2f a3f a4f a5f a6f a7f t3f t4f t5f t6f : word) (Ff : bvmap 5 word) (fcf : bv 32),
            frm0 fcf -> env c stF mF O2 sp1 tp lo -> frame c st2 stF m2 mF sp [(R, R + 320); (MV, MV + 4)] ->
            keeps psegs (fp_of addr O2k) m2 mF ->
            agree_outK Wl (kreg (bv_unsigned sp - 112) R PL) m2 mF ->
            rw_cells psegs mF (R + 256) [C4 (U_inflate_call.ic_ie rc (wz 0))] ->
            rw_cells psegs mF MV [C4 (wz (Z.b2z moved))] ->
            rw_cells psegs mF (R + 304) [C8 (wz EH'); C8 (wz (EH' - rlen buf'))] ->
            bytes_at psegs mF (addr eb + EH' - rlen buf') (zbytes buf') -> rlen buf' <= EH' <= RT_PIECE_MAX ->
            wr_at psegs mF (addr eb) RT_PIECE_MAX ->
            stk psegs mF lo (bv_unsigned sp1 + 112) ->
            Qpost (go, moved, mset_es z r1 (MFile fd eb buf')) stF
              (MS (mkR ra (wz (bv_unsigned sp1 + 112)) gp tp t0f t1f t2f s0 s1 (wz (if go then 0 else 1)) a1f a2f a3f a4f
                       a5f a6f a7f s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3f t4f t5f t6f)
                  Ff (ret_pc ra) fcf None mF (seg_rom psegs))).
  { intros go buf' EH' stF mF t0f t1f t2f a1f a2f a3f a4f a5f a6f a7f t3f t4f t5f t6f Ff fcf FRMF ENVF FRF KF AOF CENF
      CMVF CHF BFF RHF WEF STKF.
    clear RC3. unfold Qpost.
    assert (SPE : wz (bv_unsigned sp1 + 112) = sp).
    { rewrite HS1. replace (bv_unsigned sp - 112 + 112) with (bv_unsigned sp) by lia. apply Z_to_bv_bv_unsigned. }
    rewrite SPE.
    assert (STKS : stk psegs mF (bv_unsigned sp1) (bv_unsigned sp)).
    { replace (bv_unsigned sp) with (bv_unsigned sp1 + 112) by lia.
      exact (proj2 (stk_split psegs mF lo (bv_unsigned sp1) (bv_unsigned sp1 + 112) STKF ltac:(lia))). }
    pose proof (ao_transK _ _ _ _ _ _ AO12 AOF) as AO1F.
    pose proof (ao_transK _ _ _ _ _ _ AO01 AO1F) as AO0F.
    exists t0f, t1f, t2f, (wz (if go then 0 else 1)), a1f, a2f, a3f, a4f, a5f, a6f, a7f, t3f, t4f, t5f, t6f, Ff, fcf, mF.
    split; [reflexivity|]. split; [exact FRMF|].
    split.
    { eapply L_perm; [| eapply (ret_env addr env frame client LAWS); [exact ENVF| exact E| lia| exact STKS]].
      unfold O2, O1, r1. cbn [snd]. unfold rown_c. cbn [m_ds m_is m_cbuf m_obuf mset_es].
      rewrite <- !app_assoc. apply Permutation_app_head. apply Permutation_app_head.
      exact (Permutation_app_comm [(m_cbuf z r, RT_PIECE_MAX); (m_obuf z r, RT_PIECE_MAX)] (isown is1)). }
    split.
    { assert (OX : forall l h, R <= l -> h <= R + RT_RUN -> forall x, outside [(R, R + RT_RUN); (MV, MV + 4)] x ->
                     outside [(l, h)] x).
      { intros l h H1 H2 x [Hx _]. split; [unfold RT_RUN in H2, Hx; clear - H1 H2 Hx; lia| exact I]. }
      assert (OS : forall x, outside [(R, R + RT_RUN); (MV, MV + 4)] x -> outside [(R, R + 320); (MV, MV + 4)] x).
      { intros x [Hx1 [Hx2 _]]. split; [unfold RT_RUN in Hx1; clear - Hx1; lia|]. split; [exact Hx2| exact I]. }
      pose proof (L_fmono _ _ _ _ _ sp _ _ _ FR1 ltac:(lia) (OX R (R + 320) ltac:(lia) ltac:(unfold RT_RUN; lia))) as G1.
      pose proof (L_fmono _ _ _ _ _ sp _ _ _ FRAME2 ltac:(lia)
                    (OX (R + 120) (R + 120 + 112) ltac:(lia) ltac:(unfold RT_RUN; lia))) as G2.
      pose proof (L_fmono _ _ _ _ _ sp _ _ _ FRF ltac:(lia) OS) as G3.
      eapply L_ftr; [exact G1|]. eapply L_ftr; [exact G2| exact G3]. }
    split.
    { change ((R + 8, R + 120) :: fp_of addr (Ok ++ dsown (m_ds z r) ++ [(m_cbuf z r, RT_PIECE_MAX)]))
        with ([(R + 8, R + 120)] ++ fp_of addr (Ok ++ dsown (m_ds z r) ++ [(m_cbuf z r, RT_PIECE_MAX)])).
      apply keeps_app.
      { apply keeps_of_eq. intros x Hx. apply not_outside1I in Hx.
Local Ltac sp_on ::= fail.
        apply AO0F; [unfold kreg; lia| unfold Wl; cbn [outside app]; unfold rlp in RLO, MVR; repeat split; lia]. }
Local Ltac sp_on ::= idtac.
      assert (I1 : incl (fp_of addr (Ok ++ dsown (m_ds z r) ++ [(m_cbuf z r, RT_PIECE_MAX)])) (fp_of addr (Ob ++ rown r))).
      { unfold fp_of. apply incl_map. intros y Hy. unfold Ob, rown_c. clear - Hy. rewrite !in_app_iff in *.
        cbn [In] in *. tauto. }
      assert (I2 : incl (fp_of addr (Ok ++ dsown (m_ds z r) ++ [(m_cbuf z r, RT_PIECE_MAX)]))
                        ((P, P + rlen (m_iin z r)) :: fp_of addr (O1 ++ []))).
      { rewrite app_nil_r. intros y Hy. right. unfold O1, Ob. clear - Hy. rewrite !fp_of_appI in *.
        rewrite !in_app_iff in *. tauto. }
      assert (I3 : incl (fp_of addr (Ok ++ dsown (m_ds z r) ++ [(m_cbuf z r, RT_PIECE_MAX)])) (fp_of addr O2k)).
      { unfold O2k. intros y Hy. clear - Hy. rewrite !fp_of_appI in *. rewrite !in_app_iff in *. tauto. }
      eapply keeps_trans; [eapply keeps_incl; [exact KM1| exact I1]|].
      eapply keeps_trans; [eapply keeps_incl; [exact KEEP2| exact I2]| eapply keeps_incl; [exact KF| exact I3]]. }
    (* the run as the model's next, at mF *)
    cbv beta. cbn [fst snd]. unfold rcore_cA, rcellsA.
    unfold r1. cbn [m_ds m_is m_din m_iin m_ik m_end m_es m_cbuf m_obuf mset_es].
    assert (KF2 : forall V, incl V (fp_of addr O2k) -> keeps psegs V m2 mF)
      by (intros V HV; eapply keeps_incl; [exact KF| exact HV]).
    assert (CBO2 : In (m_cbuf z r, RT_PIECE_MAX) O2k).
    { unfold O2k. apply in_or_app. left. apply in_or_app. left. apply in_or_app. right. apply in_or_app. right.
      left. reflexivity. }
    assert (C0F : rw_cells psegs mF R [C8 (wz PL)]) by (eapply ao_carryK; [exact AO0F| exact C0| ktacf| djf]).
    assert (C1F : rw_cells psegs mF (R + 8)
                    (zpub n1 (rlen (m_din z r)) (zc_dtin z (m_ds z r)) o1 q1 (zc_dtout z (m_ds z r)) p1 p1'))
      by (eapply ao_carryK; [exact AO0F| exact C1| ktacf| djf]).
    assert (C2F : rw_cells psegs mF (R + 120)
                    (zpub (P + used) (rlen (m_iin z r) - used) (zc_itin z is1) (addr (m_obuf z r) + rlen outb)
                          (st_out st - rlen outb) (zc_itout z is1) p1n p2n))
      by (eapply ao_carryK; [exact AOF| exact ZP2| ktacf| djf]).
    assert (CCBF : rw_cells psegs mF (R + 232) [C8 (wz (addr (m_cbuf z r)))])
      by (eapply ao_carryK; [exact AO0F| exact CCB| ktacf| djf]).
    assert (COBF : rw_cells psegs mF (R + 240) [C8 (wz (addr (m_obuf z r)))])
      by (eapply ao_carryK; [exact AO0F| exact COB| ktacf| djf]).
    assert (CIKF : rw_cells psegs mF (R + 248) [C8 (wz (Z.of_nat (m_ik z r) + 1))])
      by (eapply ao_carryK; [exact AO1F| exact IK1| ktacf| djf]).
    rewrite ic_ie_endA in CENF.
    assert (BINF : bytes_at psegs mF (P + used) (zbytes (skipn (Z.to_nat used) (m_iin z r)))).
    { destruct PLOC as [[E0 _]|[L1 U1]].
      - assert (U0 : used = 0) by (rewrite E0 in USED; unfold rlen in USED; cbn in USED; lia).
        rewrite E0, U0. cbn [skipn]. apply bytes_at_nilA. unfold rlen in P1. rewrite E0 in P1. cbn [length Z.of_nat] in P1. lia.
      - assert (B2 : bytes_at psegs m2 P (zbytes (m_iin z r))).
        { eapply bytes_keepsA; [exact KEEP2| exact BIN1|]. intros x Hx Ho. rewrite zbytes_lengthA in Hx. cbn [outside] in Ho.
          destruct Ho as [Ho _]. apply Ho. unfold rlen. lia. }
        pose proof (bytes_at_skipA _ _ _ (Z.to_nat used) B2 ltac:(rewrite zbytes_lengthA; unfold rlen in USED; lia)) as B3.
        rewrite <- zbytes_skipnA in B3. replace (P + Z.of_nat (Z.to_nat used)) with (P + used) in B3 by lia.
        eapply bytes_keepsA; [exact KF| exact B3|]. intros x Hx. rewrite zbytes_lengthA, length_skipn in Hx.
        apply (in_fp_not_outsideFA _ (m_cbuf z r) RT_PIECE_MAX); [exact CBO2| unfold rlen, RT_PIECE_MAX in *; lia]. }
    assert (DSF : dsr (m_ds z r) mF (R + 8)).
    { eapply DSR_K; [exact DS1|].
      change ((R + 8 + 48, R + 8 + 112) :: fp_of addr (dsown (m_ds z r)))
        with ([(R + 8 + 48, R + 8 + 112)] ++ fp_of addr (dsown (m_ds z r))).
      apply keeps_app.
      - apply keeps_of_eq. intros x Hx. apply not_outside1I in Hx.
Local Ltac sp_on ::= fail.
        apply AO1F; [unfold kreg; lia| cbn [outside app]; unfold Wl; cbn [outside]; unfold rlp in RLO, MVR; repeat split; lia].
Local Ltac sp_on ::= idtac.
      - eapply keeps_trans; [eapply keeps_incl; [exact KEEP2|]| apply KF2].
        + intros y Hy. right. rewrite app_nil_r. unfold O1. clear - Hy. rewrite !fp_of_appI. rewrite !in_app_iff.
          tauto.
        + unfold O2k. intros y Hy. clear - Hy. rewrite !fp_of_appI. rewrite !in_app_iff. tauto. }
    assert (ISF : isr is1 mF (R + 120)).
    { eapply ISR_K; [exact IS2|].
      change ((R + 120 + 48, R + 120 + 112) :: fp_of addr (isown is1))
        with ([(R + 120 + 48, R + 120 + 112)] ++ fp_of addr (isown is1)).
      apply keeps_app.
      - apply keeps_of_eq. intros x Hx. apply not_outside1I in Hx.
Local Ltac sp_on ::= fail.
        apply AOF; [unfold kreg; lia| unfold Wl; cbn [outside]; unfold rlp in RLO, MVR; repeat split; lia].
Local Ltac sp_on ::= idtac.
      - apply KF2. unfold O2k. intros y Hy. clear - Hy. rewrite !fp_of_appI. rewrite !in_app_iff. tauto. }
    split; [reflexivity|].
    split.
    { split; [| split; [exact DSF| exact ISF]].
      split; [exact C0F|].
      split; [exists n1, o1, q1, p1, p1'; exact C1F|].
      split.
      { exists (P + used), (addr (m_obuf z r) + rlen outb), (st_out st - rlen outb), p1n, p2n.
        split; [rewrite rlen_skipnA by exact USED; exact C2F|].
        split; [exact BINF|]. split.
        - rewrite <- (firstn_skipn (Z.to_nat used) (m_iin z r)) in FIN. apply Forall_app in FIN. exact (proj2 FIN).
        - destruct PLOC as [[E0 P00]|[L1 U1]];
            [left; split; [rewrite E0; destruct (Z.to_nat used); reflexivity|
                           rewrite E0 in USED; unfold rlen in USED; cbn in USED; lia]| right].
          rewrite rlen_skipnA by exact USED. unfold RT_PIECE_MAX. lia. }
      split.
      { apply c3_joinA.
        - exact CCBF.
        - eapply rwc_eq; [exact COBF| lia].
        - eapply rwc_eq; [replace (Z.of_nat (S (m_ik z r))) with (Z.of_nat (m_ik z r) + 1) by lia; exact CIKF| lia].
        - rewrite ME. eapply rwc_eq; [exact CENF| lia]. }
      split; [exact RDIN|]. split.
      - unfold rlen in RIIN |- *. rewrite length_skipn. lia.
      - split; [unfold bufs_ok, RT_PIECE_MAX; exact BOK|].
        (* r7 ((R) mirrored): cbuf kept by inflate and the expect tail; obuf from inflate's post, kept after *)
        assert (CBK2 : In (addr (m_cbuf z r), addr (m_cbuf z r) + RT_PIECE_MAX)
                          ((P, P + rlen (m_iin z r)) :: fp_of addr (O1 ++ []))).
        { right. rewrite app_nil_r. unfold fp_of. apply in_map_iff. exists (m_cbuf z r, RT_PIECE_MAX).
          split; [reflexivity|]. unfold O1. apply in_or_app. right. apply in_or_app. right. left. reflexivity. }
        assert (CBKF : In (addr (m_cbuf z r), addr (m_cbuf z r) + RT_PIECE_MAX) (fp_of addr O2k)).
        { unfold fp_of. apply in_map_iff. exists (m_cbuf z r, RT_PIECE_MAX). split; [reflexivity| exact CBO2]. }
        assert (OBKF : In (addr (m_obuf z r), addr (m_obuf z r) + RT_PIECE_MAX) (fp_of addr O2k)).
        { unfold fp_of. apply in_map_iff. exists (m_obuf z r, RT_PIECE_MAX). split; [reflexivity|].
          unfold O2k. apply in_or_app. left. apply in_or_app. right. left. reflexivity. }
        split.
        + apply (wr_at_keeps_rA _ m2 mF (addr (m_cbuf z r)) RT_PIECE_MAX _ _ KF CBKF); [lia| lia|].
          exact (wr_at_keeps_rA _ m1 m2 (addr (m_cbuf z r)) RT_PIECE_MAX _ _ KEEP2 CBK2 ltac:(lia) ltac:(lia) WCB1).
        + exact (wr_at_keeps_rA _ m2 mF (addr (m_obuf z r)) RT_PIECE_MAX _ _ KF OBKF ltac:(lia) ltac:(lia) WOB2). }
    split.
    { (* CMP at mF: es_relA at MFile and fcmpA *)
      split.
      - cbn [es_relA]. exists EH'.
        split; [apply esf_joinA; [eapply ao_carryK; [exact AO0F| exact ESX| ktacf| djf]|
                                  eapply ao_carryK; [exact AO0F| exact ESO| ktacf| djf]|
                                  eapply ao_carryK; [exact AO0F| exact ESF| ktacf| djf]]|].
        split; [apply ebf_joinA; [eapply ao_carryK; [exact AO0F| exact ESEB| ktacf| djf]| exact CHF]|].
        split; [exact BFF|].
        split; [exact RHF| exact RFD].
      - unfold fcmpA. split; [exists buf'; reflexivity|]. split; [exact EB0|]. split; [exact EB1| exact WEF]. }
    split; [exact CMVF|].
    split.
    { (* the run's 320 bytes, from their pieces *)
      pose proof (rwc_cut m R 320 j320 0 120 J ltac:(lia)) as Q0. replace (R + Z.of_nat 0) with R in Q0 by lia.
      pose proof (rwc_cut m R 320 j320 232 16 J ltac:(lia)) as Q2. replace (R + Z.of_nat 232) with (R + 232) in Q2 by lia.
      pose proof (rwc_cut m R 320 j320 260 44 J ltac:(lia)) as Q5. replace (R + Z.of_nat 260) with (R + 260) in Q5 by lia.
      assert (Q0F : rw_cells psegs mF R [CB 120 (firstn 120 (skipn 0 j320))])
        by (eapply ao_carryK; [exact AO0F| exact Q0| ktacf| djf]).
      assert (Q1F : rw_cells psegs mF (R + 120) [CB 112 j112]) by (eapply ao_carryK; [exact AOF| exact CB2| ktacf| djf]).
      assert (Q2F : rw_cells psegs mF (R + 232) [CB 16 (firstn 16 (skipn 232 j320))])
        by (eapply ao_carryK; [exact AO0F| exact Q2| ktacf| djf]).
      assert (Q5F : rw_cells psegs mF (R + 260) [CB 44 (firstn 44 (skipn 260 j320))])
        by (eapply ao_carryK; [exact AO0F| exact Q5| ktacf| djf]).
      pose proof (rwc_join _ _ _ _ _ Q0F
                   (rwc_join _ _ _ _ _ Q1F
                     (rwc_join _ _ _ _ _ Q2F
                       (rwc_join _ _ _ _ _ CIKF
                         (rwc_join _ _ _ _ _ CENF
                           (rwc_join _ _ _ _ _ Q5F CHF ltac:(cbn [cells_size csize]; lia))
                           ltac:(cbn [cells_size csize]; lia))
                         ltac:(cbn [cells_size csize]; lia))
                       ltac:(cbn [cells_size csize]; lia))
                     ltac:(cbn [cells_size csize]; lia))
                   ltac:(cbn [cells_size csize]; lia)) as ALL.
      eexists. exact (rwc_flat _ _ _ ALL). }
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|]. split; [intros HI0; cbn [m_iin]; rewrite HI0; apply skipn_nil|].
    rewrite TO. apply Z.mod_pos_bound. lia. }
  (* PLOC and BOK's apart-ness are used up: drop the disjunctions, so lia stays quick *)
  destruct BOK as (BK1 & BK2 & BK3 & BK4 & _). clear PLOC.
  (* the cells the post-inflate walks read, at m2 *)
  assert (FRC2 : rw_cells psegs m2 (bv_unsigned sp1)
                   (UA_inflate_call.ica_frame (CB 8 jk) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
  { rewrite HS1. eapply ao_carryK; [exact AO12| exact FRC| ktacf| djf]. }
  assert (CEN2 : rw_cells psegs m2 (R + 256) [C4 (wz 0)]).
  { rewrite ME in CEN. eapply ao_carryK; [exact AO02| exact CEN| ktacf| djf]. }
  assert (CMV2 : rw_cells psegs m2 MV [C4 xmv]) by (eapply ao_carryK; [exact AO02| exact CMV| ktacf| djf]).
  assert (ESF2 : rw_cells psegs m2 (R + 288) [C4 (wz fd)]) by (eapply ao_carryK; [exact AO02| exact ESF| ktacf| djf]).
  assert (COB2 : rw_cells psegs m2 (R + 240) [C8 (wz (addr (m_obuf z r)))])
    by (eapply ao_carryK; [exact AO02| exact COB| ktacf| djf]).
  assert (ESEB2 : rw_cells psegs m2 (R + 296) [C8 (wz (addr eb))])
    by (eapply ao_carryK; [exact AO02| exact ESEB| ktacf| djf]).
  assert (ESHO2 : rw_cells psegs m2 (R + 304) [C8 (wz EH); C8 (wz (EH - rlen buf))])
    by (eapply ao_carryK; [exact AO02| exact ESHO| ktacf| djf]).
  destruct (istep_slotA m2 PL pl (m_ik z r) PC2 POK) as (SLO2 & _ & _ & _ & _). fold st in SLO2.
  destruct (zpub_splitA _ _ _ _ _ _ _ _ _ _ ZP2) as (_ & ZO2 & _).
  assert (AOUTC : ro_cells psegs m2 (R + 152) [C4 (wz (st_out st - rlen outb))]).
  { assert (H : rw_cells psegs m2 (R + 120 + 24) ([C8 (wz (addr (m_obuf z r) + rlen outb))]
                                                  ++ [C4 (wz (st_out st - rlen outb))])) by exact ZO2.
    apply rwc_app in H. destruct H as [_ H]. cbn [cells_size csize] in H. eapply roc_eq; [exact (proj1 H)| lia]. }
  pose proof (zpub_readsA _ _ _ _ _ _ _ _ _ _ ZP2) as (AIN2C & _ & _).
  replace (R + 120 + 8) with (R + 128) in AIN2C by lia.
  pose proof (Z.mod_pos_bound (Z.of_nat (m_ik z r) mod 2 ^ 64) (Z.of_nat (p_ni pl)) ltac:(lia)) as KMB.
  set (kz := (Z.of_nat (m_ik z r) mod 2 ^ 64) mod Z.of_nat (p_ni pl)) in *.
  set (S3 := PL + 24 * kz) in *.
  assert (ICC : UA_inflate_call.ica_common m2 R MV S3 (st_out st) (st_out st - rlen outb) (rlen (m_iin z r) - used) fd
                  (addr (m_obuf z r)) (wz 0) xmv).
  { unfold UA_inflate_call.ica_common. split; [exact SLO2|]. split; [exact AOUTC|]. split; [exact AIN2C|].
    split; [exact CEN2|]. split; [exact CMV2|]. split; [exact (proj1 ESF2)| exact (proj1 COB2)]. }
  assert (ICR : U_inflate_call.ic_ranges R MV S3 rc (st_out st) (st_out st - rlen outb) (rlen (m_iin z r) - used)
                  (rlen (m_iin z r)) fd).
  { unfold U_inflate_call.ic_ranges, S3. unfold rlen in *. unfold rlp in MVR, MVP. repeat split; lia. }
  clear RC3.
  assert (GOT : 0 <= rlen outb) by (unfold rlen; lia).
  (* the shadow past inflate (LA2 + LA5): the run, the step's out cell (in the plan), *moved *)
  assert (XC2 : xin_client client c s sp1 [(R + 120, R + 120 + 112)])
    by exact (xin1 client c s sp1 R 320 (R + 120) (R + 120 + 112) CR1 ltac:(lia) ltac:(lia)).
  assert (ZR2 : zshR psegs m2 R 40)
    by (eapply (zshR_keep m1 m2 R 40 R 320 (sha_keep env frame client c s st2 m1 m2 sp1 _ _ _ _ R 320 LSF LSA E1s FRAME2
                                              XC2 CR1) RM8); [lia| lia| exact ZR1]).
  assert (ZP2s : zshR psegs m2 PL 54)
    by (eapply (zshR_keep m1 m2 PL 54 PL 432 (sha_keep env frame client c s st2 m1 m2 sp1 _ _ _ _ PL 432 LSF LSA E1s
                                                FRAME2 XC2 CP1) PM8); [lia| lia| exact ZP1]).
  assert (ZS3 : zshR psegs m2 (S3 + 248) 1).
  { pose proof (zshR_sub m2 PL 54 (3 * Z.to_nat kz + 31) 1 PM8 ltac:(lia) ZP2s ltac:(lia)) as H.
    replace (PL + 8 * Z.of_nat (3 * Z.to_nat kz + 31)) with (S3 + 248) in H by (unfold S3; lia). exact H. }
  assert (ZMV2 : zshR psegs m2 MV 1)
    by (exact (zshR1_keep m1 m2 MV 4 MV (sha_keep env frame client c s st2 m1 m2 sp1 _ _ _ _ MV 4 LSF LSA E1s FRAME2
                                           XC2 CM1) ltac:(lia) ZMV1)).
  pose proof (SPLx (S3 + 248) ltac:(unfold S3; lia)) as SS3.
  assert (S38 : S3 mod 8 = 0).
  { unfold S3. replace (PL + 24 * kz) with ((PL / 8 + 3 * kz) * 8) by (pose proof (Z.div_mod PL 8 ltac:(lia)); lia).
    apply Z_mod_mult. }
  assert (CS3 : client c s sp (S3 + 248) 1) by (eapply L_csub; [exact CLP| unfold S3; lia| unfold S3; lia| lia]).
  assert (FSR : UA_inflate_call.ica_far (shad (S3 + 248)) 1 R 320)
    by exact (sha_apart_1 env client _ _ _ _ _ _ _ (S3 + 248) R 320 LSA E CS3 CLR ltac:(lia)).
  assert (FSM : UA_inflate_call.ica_far (shad (S3 + 248)) 1 MV 4)
    by exact (sha_apart_1 env client _ _ _ _ _ _ _ (S3 + 248) MV 4 LSA E CS3 CLM ltac:(lia)).
  assert (SHM : forall mm, zshR psegs mm R 40 -> zshR psegs mm (S3 + 248) 1 -> zshR psegs mm MV 1 ->
                  UA_inflate_call.ica_shM mm lo R MV S3).
  { intros mm H1 H2 H3. unfold UA_inflate_call.ica_shM, UA_inflate_call.ica_shR.
    split; [split; [exact RM8| split; [exact H1| split; [lia| exact FRR]]]|].
    split; [exact S38|]. split; [exact H2|]. split; [exact H3|].
    split; [lia|]. split; [lia|]. split; [exact FSR|]. split; [exact FSM|]. split; [exact FMR|].
    split; [exact FMM| exact FRV]. }
  assert (SHR : forall mm, zshR psegs mm R 40 -> UA_inflate_call.ica_shR mm lo R).
  { intros mm H1. unfold UA_inflate_call.ica_shR. split; [exact RM8| split; [exact H1| split; [lia| exact FRR]]]. }
  assert (CLF : forall stx, Forall (fun iv => client c stx sp1 (fst iv) (snd iv - fst iv)) [(R, R + 320); (MV, MV + 4)]).
  { intros stx. constructor.
    - cbn [fst snd]. replace (R + 320 - R) with 320 by lia. apply (CRs stx).
    - constructor; [| constructor]. cbn [fst snd]. replace (MV + 4 - MV) with 4 by lia. apply (L_cstate c s). exact CM1. }
  assert (CLFs : forall stx, Forall (fun iv => client c stx sp (fst iv) (snd iv - fst iv)) [(R, R + 320); (MV, MV + 4)]).
  { intros stx. constructor.
    - cbn [fst snd]. replace (R + 320 - R) with 320 by lia. apply (L_cstate c s). exact CLR.
    - constructor; [| constructor]. cbn [fst snd]. replace (MV + 4 - MV) with 4 by lia. apply (L_cstate c s). exact CLM. }
  assert (OBO : In (m_obuf z r, RT_PIECE_MAX) O2k)
    by (unfold O2k; apply in_or_app; left; apply in_or_app; right; left; reflexivity).
  assert (KO2 : forall mx mx', keeps psegs (fp_of addr O2) mx mx' -> keeps psegs (fp_of addr O2k) mx mx').
  { intros mx mx' K. eapply keeps_incl; [exact K|]. rewrite EO2. cbn [app fp_of map]. intros y Hy. right. exact Hy. }
  (* a segment writing only the free stack below sp1 and the run's cells keeps env, the frame and the owned blocks *)
  assert (STEPW : forall stx mx my (W : list (Z * Z)),
            env c stx mx O2 sp1 tp lo -> munch W mx my -> wmono psegs mx my -> mem_inv psegs my ->
            Forall (fun iv => (lo <= fst iv /\ snd iv <= bv_unsigned sp1)
                              \/ Exists (fun cv => fst cv <= fst iv /\ snd iv <= snd cv) [(R, R + 320); (MV, MV + 4)]) W ->
            (forall x, outside ((lo, bv_unsigned sp1) :: [(R, R + 320); (MV, MV + 4)]) x -> outside W x) ->
            env c stx my O2 sp1 tp lo /\ frame c stx stx mx my sp [(R, R + 320); (MV, MV + 4)]
            /\ keeps psegs (fp_of addr O2) mx my /\ agree_outK W (kreg (bv_unsigned sp - 112) R PL) mx my).
  { intros stx mx my W EX MUx WMx MIx HWF HW.
    assert (MUx' : munch ((lo, bv_unsigned sp1) :: [(R, R + 320); (MV, MV + 4)] ++ fp_of addr O2) mx my).
    { eapply munch_weaken; [| exact MUx]. intros x Hx. apply HW. cbn [outside app] in Hx |- *.
      destruct Hx as (H1 & H2 & H3 & _). repeat split; assumption. }
    destruct (L_cwl c stx mx my O2 sp1 tp lo [(R, R + 320); (MV, MV + 4)] EX (CLF stx) MUx' WMx MIx) as [EY FRY].
    split; [exact EY|]. split; [exact (L_fmono _ _ _ _ _ sp _ _ _ FRY ltac:(lia) (fun x H => H))|].
    split; [eapply keeps_of_munch; [exact MUx| exact WMx|];
            eapply (apart_writesFA c stx mx O2 sp1 tp lo [(R, R + 320); (MV, MV + 4)]); [exact EX| exact (CLF stx)| exact HWF]|].
    apply ao_munchK. exact MUx. }
  assert (AOW : forall mx my W, agree_outK Wl (kreg (bv_unsigned sp - 112) R PL) m2 mx -> agree_outK W (kreg (bv_unsigned sp - 112) R PL) mx my ->
                (forall x, outside Wl x -> outside W x) -> agree_outK Wl (kreg (bv_unsigned sp - 112) R PL) m2 my).
  { intros mx my W A1 A2 HW. eapply ao_subK; [exact (ao_transK _ _ _ _ _ _ A1 A2)|].
    intros x _ Ho. apply outside_app2A; [exact Ho| apply HW; exact Ho]. }
  (* r8 ((R),                  ): ebuf's writability is threaded, not read off env by L_owr: fcmpA gives it at entry,
     the free-stack segments keep it (wmono), inflate and memcmp keep it (ebuf is owned), read gives it back *)
  assert (EBF2 : In (addr eb, addr eb + RT_PIECE_MAX) (fp_of addr O2)) by (rewrite EO2; left; reflexivity).
  assert (WEB2 : wr_at psegs m2 (addr eb) RT_PIECE_MAX).
  { assert (EBK2 : In (addr eb, addr eb + RT_PIECE_MAX) ((P, P + rlen (m_iin z r)) :: fp_of addr (O1 ++ []))).
    { right. rewrite app_nil_r. unfold fp_of. apply in_map_iff. exists (eb, RT_PIECE_MAX).
      split; [reflexivity|]. unfold O1, Ob. left. reflexivity. }
    exact (wr_at_keeps_rA _ m1 m2 (addr eb) RT_PIECE_MAX _ _ KEEP2 EBK2 ltac:(lia) ltac:(lia)
             (wr_at_transport psegs m m1 _ _ EBW WM1)). }
  assert (EBO2 : In (eb, RT_PIECE_MAX) O2) by (rewrite EO2; left; reflexivity).
  assert (OBO2 : In (m_obuf z r, RT_PIECE_MAX) O2).
  { unfold O2. apply in_or_app. left. apply in_or_app. right. left. reflexivity. }
  assert (OBX : forall mx, keeps psegs (fp_of addr O2k) m2 mx -> bytes_at psegs mx (addr (m_obuf z r)) (zbytes outb)).
  { intros mx K. eapply bytes_keepsA; [exact K| exact OB2|]. intros x Hx. rewrite zbytes_lengthA in Hx.
    apply (in_fp_not_outsideFA _ (m_obuf z r) RT_PIECE_MAX); [exact OBO| unfold rlen, RT_PIECE_MAX in *; lia]. }
  assert (MOV1 : 0 < rlen outb -> Z.b2z moved = 1).
  { intros H. unfold moved. replace (rlen outb =? 0) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity. }
  (* ebuf's buffered bytes, from the entry to m2 *)
  assert (ESB2 : bytes_at psegs m2 (addr eb + (EH - rlen buf)) (zbytes buf)).
  { replace (addr eb + (EH - rlen buf)) with (addr eb + EH - rlen buf) by lia.
    assert (EBO : In (eb, RT_PIECE_MAX) (Ob ++ rown r)) by (unfold Ob; left; reflexivity).
    assert (EB1' : bytes_at psegs m1 (addr eb + EH - rlen buf) (zbytes buf)).
    { eapply bytes_keepsA; [exact KM1| exact ESB|]. intros x Hx. rewrite zbytes_lengthA in Hx.
      apply (in_fp_not_outsideFA _ eb RT_PIECE_MAX); [exact EBO| unfold rlen, RT_PIECE_MAX in *; lia]. }
    eapply bytes_keepsA; [exact KEEP2| exact EB1'|]. intros x Hx Ho. rewrite zbytes_lengthA in Hx. cbn [outside] in Ho.
    destruct Ho as [_ Ho]. revert Ho. apply (in_fp_not_outsideFA _ eb RT_PIECE_MAX).
    - rewrite app_nil_r. unfold O1, Ob. left. reflexivity.
    - unfold rlen, RT_PIECE_MAX in *. lia. }
  (* the frame's first cell after s2fr / s2fc *)
  set (x0f := wz (((R + 288) mod 8) + 3)).
  (** the expect loop, by its fuel: at read(efd, ebuf, ..) with nothing buffered, and at memcmp of the next chunk *)
  assert (LOOP : forall f : nat,
    (forall (q : list Z) (EH' Kr Qr : Z) (stx : St) (mx : mem)
            (t0x t1x t2x a3x a4x a5x a6x a7x s6x s8x t3x t4x t5x t6x : word) (Fx : bvmap 5 word) (fcx : bv 32),
       Kr = rlen q -> Qr = addr (m_obuf z r) + (rlen outb - rlen q) ->
       1 <= rlen q <= rlen outb -> q = skipn (Z.to_nat (rlen outb - rlen q)) outb ->
       frm0 fcx -> env c stx mx O2 sp1 tp lo -> frame c st2 stx m2 mx sp [(R, R + 320); (MV, MV + 4)] ->
       keeps psegs (fp_of addr O2k) m2 mx -> agree_outK Wl (kreg (bv_unsigned sp - 112) R PL) m2 mx ->
       rw_cells psegs mx (R + 256) [C4 (U_inflate_call.ic_ie rc (wz 0))] -> rw_cells psegs mx MV [C4 (wz 1)] ->
       rw_cells psegs mx (R + 304) [C8 (wz EH'); C8 (wz EH')] -> 0 <= EH' <= RT_PIECE_MAX ->
       rw_cells psegs mx (bv_unsigned sp1) (UA_inflate_call.ica_frame (C8 x0f) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
       zshR psegs mx R 40 -> wr_at psegs mx (addr eb) RT_PIECE_MAX ->
       implM psegs (mexpect_file e z f (mset_es z r1 (MFile fd eb [])) q) stx Qx
         (MS (mkR (wz UA_inflate_call.ica_ret3) sp1 gp tp t0x t1x t2x (wz (R + 296)) (wz Kr) (wz fd) (wz (addr eb))
                  (wz (Z.min Kr 65536)) a3x a4x a5x a6x a7x (wz Qr) (wz (R + 288)) (wz (R + 312)) (wz (R + 304)) s6x
                  (wz (shad (R + 288))) s8x (wz (shad (R + 312))) (wz (shad (R + 304))) (wz (shad (R + 296)))
                  t3x t4x t5x t6x)
             Fx (wz UA_inflate_call.ica_read) fcx None mx (seg_rom psegs)))
    /\ (forall (q buf' : list Z) (EH' EOFF Kr Qr S5r : Z) (a1x : word) (stx : St) (mx : mem)
               (t0x t1x t2x a3x a4x a5x a6x a7x t3x t4x t5x t6x : word) (Fx : bvmap 5 word) (fcx : bv 32),
       Kr = rlen q -> Qr = addr (m_obuf z r) + (rlen outb - rlen q) ->
       1 <= rlen q <= rlen outb -> q = skipn (Z.to_nat (rlen outb - rlen q)) outb ->
       S5r = Z.min (EH' - EOFF) Kr -> a1x = wz (addr eb + EOFF) ->
       EH' - EOFF = rlen buf' -> 0 <= EOFF -> EH' <= RT_PIECE_MAX -> 1 <= rlen buf' ->
       bytes_at psegs mx (addr eb + EOFF) (zbytes buf') ->
       frm0 fcx -> env c stx mx O2 sp1 tp lo -> frame c st2 stx m2 mx sp [(R, R + 320); (MV, MV + 4)] ->
       keeps psegs (fp_of addr O2k) m2 mx -> agree_outK Wl (kreg (bv_unsigned sp - 112) R PL) m2 mx ->
       rw_cells psegs mx (R + 256) [C4 (U_inflate_call.ic_ie rc (wz 0))] -> rw_cells psegs mx MV [C4 (wz 1)] ->
       rw_cells psegs mx (R + 304) [C8 (wz EH'); C8 (wz EOFF)] ->
       rw_cells psegs mx (bv_unsigned sp1) (UA_inflate_call.ica_frame (C8 x0f) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
       zshR psegs mx R 40 -> wr_at psegs mx (addr eb) RT_PIECE_MAX ->
       implM psegs (mexpect_file e z f (mset_es z r1 (MFile fd eb buf')) q) stx Qx
         (MS (mkR (wz UA_inflate_call.ica_ret4) sp1 gp tp t0x t1x t2x (wz (R + 296)) (wz Kr) (wz Qr) a1x (wz S5r)
                  a3x a4x a5x a6x a7x (wz Qr) (wz (R + 288)) (wz (R + 312)) (wz (R + 304)) (wz S5r)
                  (wz (shad (R + 288))) (wz EOFF) (wz (shad (R + 312))) (wz (shad (R + 304))) (wz (shad (R + 296)))
                  t3x t4x t5x t6x)
             Fx (wz UA_inflate_call.ica_memcmp) fcx None mx (seg_rom psegs)))).
  { induction f as [|f IH].
    { split; intros; rewrite mexpect_file_0A; apply implM_eunrFA. }
    destruct IH as [IHR IHC].
    split.
    - (* read(efd, ebuf, min(k, 65536)) *)
      intros q EH' Kr Qr stx mx t0x t1x t2x a3y a4y a5y a6y a7y s6x s8x t3x t4x t5x t6x Fx fcx
             EK EQr QR QE FMx Ex FRx KPx AOx CEx CMx CHx REx FCx ZRx WEx.
      assert (QN : q <> []) by (intros H; subst q; unfold rlen in QR; cbn in QR; lia).
      rewrite (mexpect_file_readA f (mset_es z r1 (MFile fd eb [])) fd eb q QN eq_refl).
      apply (implM_ebind e MON). eapply implM_mono.
      { apply (READ [] O2k eb RT_PIECE_MAX fd (Z.min (rlen q) RT_PIECE_MAX) ltac:(unfold RT_PIECE_MAX; lia)).
        - rewrite <- EO2. exact Ex.
        - split; [reflexivity|]. split; [reflexivity|]. split; [rewrite EK; unfold RT_PIECE_MAX; reflexivity|].
          split; [split; [lia| unfold RT_PIECE_MAX; lia]|]. split; [exact EB0|]. split; [exact EB1|].
          split; [exact WEx|].
          eapply (acc_in_owned addr env _ _ _ _ _ _ _ eb RT_PIECE_MAX); [exact LSO| exact Ex| exact EBO2| lia| lia].
        - rewrite HS1. lia.
        - exact AL1.
        - exact FMx. }
      intros got st4 ms4 POST.
      destruct POST as (t0d & t1d & t2d & a0d & a1d & a2d & a3d & a4d & a5d & a6d & a7d & t3d & t4d & t5d & t6d & Fd & fcd
                        & m4 & -> & FRM4 & ENV4 & FRAME4 & KEEP4 & (WE4 & GOTP)).
      cbv beta in ENV4, KEEP4. rewrite <- EO2 in ENV4. cbn [app] in KEEP4.
      rewrite ret_pc_even by (unfold UA_inflate_call.ica_ret3; first [lia| reflexivity]).
      pose proof (ao_frameK addr env frame client LAWS _ _ _ _ _ _ _ R PL CLK FRAME4 (CRs _) (CPs _)) as AO4.
      rewrite HS1 in AO4.
      assert (FR4 : frame c st2 st4 m2 m4 sp [(R, R + 320); (MV, MV + 4)]).
      { eapply L_ftr; [exact FRx| eapply L_fmono; [exact FRAME4| lia| intros x _; exact I]]. }
      assert (KP4 : keeps psegs (fp_of addr O2k) m2 m4) by (eapply keeps_trans; [exact KPx| exact KEEP4]).
      assert (AOQ4 : agree_outK Wl (kreg (bv_unsigned sp - 112) R PL) m2 m4) by (eapply AOW; [exact AOx| exact AO4| intros x Ho; exact I]).
      assert (FC4 : rw_cells psegs m4 (bv_unsigned sp1)
                      (UA_inflate_call.ica_frame (C8 x0f) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11))
        by (rewrite HS1; eapply ao_carryK; [exact AO4| rewrite <- HS1; exact FCx| ktacf| djf]).
      assert (CE4 : rw_cells psegs m4 (R + 256) [C4 (U_inflate_call.ic_ie rc (wz 0))])
        by (eapply ao_carryK; [exact AO4| exact CEx| ktacf| djf]).
      assert (CM4 : rw_cells psegs m4 MV [C4 (wz 1)]) by (eapply ao_carryK; [exact AO4| exact CMx| ktacf| djf]).
      assert (CH4 : rw_cells psegs m4 (R + 304) [C8 (wz EH'); C8 (wz EH')])
        by (eapply ao_carryK; [exact AO4| exact CHx| ktacf| djf]).
      assert (ZR4 : zshR psegs m4 R 40)
        by (eapply (zshR_keep mx m4 R 40 R 320 (sha_keep env frame client c stx st4 mx m4 sp1 _ _ _ _ R 320 LSF LSA Ex FRAME4
                                                  (xin0 client c stx sp1) (CRs stx)) RM8); [lia| lia| exact ZRx]).
      destruct got as [bs|].
      + (* read N > 0 bytes into ebuf: e_have = N, e_off = 0, then memcmp *)
        cbv beta iota in GOTP. destruct GOTP as (A0D & RBL & BB4 & FB4).
        cbv beta iota. destruct (Z.eqb_spec (rlen bs) 0) as [B0|BP]; [apply (implM_eabort e MON)|].
        rewrite mset_es_twiceA.
Local Ltac sp_on ::= fail.
        assert (BPOS : 0 < rlen bs) by (unfold rlen in *; lia).
Local Ltac sp_on ::= idtac.
        pose proof UA_inflate_call.ica_s4p_proof as W4. unfold UA_inflate_call.ica_s4p_stmt in W4.
        subst a0d.
        eapply implM_evt.
        { apply (W4 (wz UA_inflate_call.ica_ret3) sp1 gp tp t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d (wz (R + 288)) s6x
                   (wz (shad (R + 288))) s8x t3d t4d t5d t6d ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz EH') (wz EH') x0f
                   Fd fcd m4 lo R Kr Qr (rlen bs) (addr eb));
            [exact (L_stk _ _ _ _ _ _ _ ENV4)| lia| exact FC4| lia| lia| exact (SHR m4 ZR4)|
             eapply ao_carryK_roA; [exact (ao_transK _ _ _ _ _ _ AOx AO4)| exact (proj1 ESEB2)| ktacf| unfold Wl; djf]|
             exact CH4| lzf| lzf| lzf| lzf| unfold rlp in RLO; lia| exact (L_mi _ _ _ _ _ _ _ ENV4)]. }
        intros ms5 (m5 & -> & CH5 & FC5 & STK5 & MU5 & WM5 & MI5).
Local Ltac sp_on ::= fail.
        destruct (STEPW st4 m4 m5 [(R + 304, R + 320)] ENV4 MU5 WM5 MI5 ltac:(fw1f) ltac:(hwtf)) as (E5 & FR45 & KP45 & AO45).
Local Ltac sp_on ::= idtac.
        assert (ZR5 : zshR psegs m5 R 40) by (eapply zshR_munch; [exact ZR4| exact MU5| djsf]).
        eapply (IHC q bs (rlen bs) 0 Kr Qr (Z.min (rlen bs) Kr) (wz (addr eb)) st4 m5);
          [ exact EK| exact EQr| exact QR| exact QE| rewrite Z.sub_0_r; reflexivity| rewrite Z.add_0_r; reflexivity
          | lia| lia| lzf| lia| | exact FRM4| exact E5
          | eapply L_ftr; [exact FR4| exact FR45]| eapply keeps_trans; [exact KP4| exact (KO2 _ _ KP45)]
          | eapply AOW; [exact AOQ4| exact AO45| intros x Ho; unfold Wl in Ho; cbn [outside] in Ho |- *; clear - Ho; tauto]
          | eapply ao_carryK; [exact AO45| exact CE4| ktacf| djf]| eapply ao_carryK; [exact AO45| exact CM4| ktacf| djf]
          | exact CH5| exact FC5| exact ZR5| exact (wr_at_transport psegs m4 m5 _ _ WE4 WM5)].
        rewrite Z.add_0_r. eapply bytes_keepsA; [exact KP45| exact BB4|].
        intros x Hx. rewrite zbytes_lengthA in Hx. apply (in_fp_not_outsideFA _ eb RT_PIECE_MAX).
        * exact EBO2.
        * unfold rlen, RT_PIECE_MAX in *. lia.
      + (* read failed: inflate_call returns 1 (RT_STOP) *)
        cbv beta iota in GOTP. cbv beta iota. subst a0d.
        apply (implM_eret e MON).
        pose proof UA_inflate_call.ica_s4n_proof as W4. unfold UA_inflate_call.ica_s4n_stmt in W4.
        eapply evt_mono.
        { apply (W4 (wz UA_inflate_call.ica_ret3) sp1 gp tp t0d t1d t2d (wz (R + 296)) (wz Kr) a1d a2d a3d a4d a5d a6d a7d
                   (wz Qr) (wz (R + 288)) (wz (R + 312)) (wz (R + 304)) s6x (wz (shad (R + 288))) s8x
                   (wz (shad (R + 312))) (wz (shad (R + 304))) (wz (shad (R + 296))) t3d t4d t5d t6d
                   ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x0f Fd fcd m4 lo (-1));
            [exact (L_stk _ _ _ _ _ _ _ ENV4)| lia| exact FC4| lia| exact (L_mi _ _ _ _ _ _ _ ENV4)]. }
        intros msf (-> & STKF).
        unfold Qx. cbv beta iota. apply (implM_eret e MON). apply evt_done.
        eapply (CLOSE false [] EH' st4 m4);
          [ exact FRM4| exact ENV4| exact FR4| exact KP4| exact AOQ4| exact CE4
          | rewrite MOV1 by lia; exact CM4| | | | exact WE4| exact STKF].
        * replace (EH' - rlen []) with EH' by (unfold rlen; cbn; lia). exact CH4.
        * apply bytes_at_nilA. unfold rlen, RT_PIECE_MAX in *. cbn [length Z.of_nat]. lia.
        * unfold rlen, RT_PIECE_MAX in *. cbn [length Z.of_nat]. lia.
    - (* memcmp(q, ebuf + e_off, min(e_have - e_off, k)) *)
      intros q buf' EH' EOFF Kr Qr S5r a1x stx mx t0x t1x t2x a3y a4y a5y a6y a7y t3x t4x t5x t6x Fx fcx
             EK EQr QR QE ES5 EA1 EHB EO0 EHM BL1 BFx FMx Ex FRx KPx AOx CEx CMx CHx FCx ZRx WEx.
      assert (QN : q <> []) by (intros H; subst q; unfold rlen in QR; cbn in QR; lia).
      assert (BN : buf' <> []) by (intros H; subst buf'; unfold rlen in BL1; cbn in BL1; lia).
      rewrite (mexpect_file_cmpA f (mset_es z r1 (MFile fd eb buf')) fd eb buf' q QN BN eq_refl).
      set (mm := Nat.min (length buf') (length q)).
      assert (EMM : Z.of_nat mm = S5r) by (unfold mm; rewrite ES5, EK; unfold rlen in *; lia).
      destruct (leqb (firstn mm q) (firstn mm buf')) eqn:LQ; [| apply (implM_eabort e MON)].
      apply leqb_trueA in LQ. cbv beta iota.
      assert (OBQ : bytes_at psegs mx Qr (zbytes q)).
      { rewrite EQr. pose proof (OBX mx KPx) as OB.
        pose proof (bytes_at_skipA _ _ _ (Z.to_nat (rlen outb - rlen q)) OB
                      ltac:(rewrite zbytes_lengthA; unfold rlen in *; lia)) as H.
        rewrite <- zbytes_skipnA, <- QE in H.
        replace (addr (m_obuf z r) + Z.of_nat (Z.to_nat (rlen outb - rlen q))) with (addr (m_obuf z r) + (rlen outb - rlen q))
          in H by lia.
        exact H. }
      assert (FQ : Forall (fun x => 0 <= x < 256) q) by (rewrite QE; apply Forall_skipnA; exact FOB).
      apply implM_ttA. apply implM_bind'. eapply implM_mono.
      { apply (MEMCMP O2 Qr (addr eb + EOFF) (firstn mm q) (firstn mm buf') ltac:(rewrite LQ; reflexivity)).
        - exact Ex.
        - split; [reflexivity|]. split; [exact EA1|].
          split; [f_equal; rewrite length_firstn; unfold mm in *; lia|].
          split.
          { pose proof (bytes_at_skip_takeA _ _ _ 0 mm OBQ ltac:(lia)) as H.
            replace (Qr + Z.of_nat 0) with Qr in H by lia. rewrite zbytes_firstnA. exact H. }
          split.
          { pose proof (bytes_at_skip_takeA _ _ _ 0 mm BFx ltac:(lia)) as H.
            replace (addr eb + EOFF + Z.of_nat 0) with (addr eb + EOFF) in H by lia. rewrite zbytes_firstnA. exact H. }
          split; [apply Forall_firstnA; exact FQ|]. split; [rewrite <- LQ; apply Forall_firstnA; exact FQ|].
          rewrite length_firstn. split.
          + eapply (acc_in_owned addr env _ _ _ _ _ _ _ (m_obuf z r) RT_PIECE_MAX);
              [exact LSO| exact Ex| exact OBO2| lia| unfold mm, rlen, RT_PIECE_MAX in *; lia].
          + rewrite length_firstn.
            eapply (acc_in_owned addr env _ _ _ _ _ _ _ eb RT_PIECE_MAX);
              [exact LSO| exact Ex| exact EBO2| lia| unfold mm, rlen, RT_PIECE_MAX in *; lia].
        - rewrite HS1. lia.
        - exact AL1.
        - exact FMx. }
      intros [] st5 ms5 POST.
      destruct POST as (t0d & t1d & t2d & a0d & a1d & a2d & a3d & a4d & a5d & a6d & a7d & t3d & t4d & t5d & t6d & Fd & fcd
                        & m5 & -> & FRM5 & ENV5 & FRAME5 & KEEP5 & EQ5).
      cbv beta in ENV5, KEEP5, EQ5.
      assert (A0Z : a0d = wz 0).
      { apply bv_eq. rewrite (proj2 EQ5 LQ). rewrite unsigned_lit by lia. reflexivity. }
      subst a0d.
Local Ltac sp_on ::= fail.
      rewrite ret_pc_even by (unfold UA_inflate_call.ica_ret4; first [lia| reflexivity]).
Local Ltac sp_on ::= idtac.
      pose proof (ao_frameK addr env frame client LAWS _ _ _ _ _ _ _ R PL CLK FRAME5 (CRs _) (CPs _)) as AO5.
      rewrite HS1 in AO5.
      assert (FR5 : frame c st2 st5 m2 m5 sp [(R, R + 320); (MV, MV + 4)]).
      { eapply L_ftr; [exact FRx| eapply L_fmono; [exact FRAME5| lia| intros x _; exact I]]. }
      assert (KP5 : keeps psegs (fp_of addr O2k) m2 m5) by (eapply keeps_trans; [exact KPx| exact (KO2 _ _ KEEP5)]).
      pose proof (wr_at_keeps_rA _ mx m5 (addr eb) RT_PIECE_MAX _ _ KEEP5 EBF2 ltac:(lia) ltac:(lia) WEx) as WE5.
      assert (AOQ5 : agree_outK Wl (kreg (bv_unsigned sp - 112) R PL) m2 m5) by (eapply AOW; [exact AOx| exact AO5| intros x Ho; exact I]).
      assert (FC5 : rw_cells psegs m5 (bv_unsigned sp1)
                      (UA_inflate_call.ica_frame (C8 x0f) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11))
        by (rewrite HS1; eapply ao_carryK; [exact AO5| rewrite <- HS1; exact FCx| ktacf| djf]).
      assert (CE5 : rw_cells psegs m5 (R + 256) [C4 (U_inflate_call.ic_ie rc (wz 0))])
        by (eapply ao_carryK; [exact AO5| exact CEx| ktacf| djf]).
      assert (CM5 : rw_cells psegs m5 MV [C4 (wz 1)]) by (eapply ao_carryK; [exact AO5| exact CMx| ktacf| djf]).
      assert (CH5 : rw_cells psegs m5 (R + 304) [C8 (wz EH'); C8 (wz EOFF)])
        by (eapply ao_carryK; [exact AO5| exact CHx| ktacf| djf]).
      assert (ZR5 : zshR psegs m5 R 40)
        by (eapply (zshR_keep mx m5 R 40 R 320 (sha_keep env frame client c stx st5 mx m5 sp1 _ _ _ _ R 320 LSF LSA Ex FRAME5
                                                  (xin0 client c stx sp1) (CRs stx)) RM8); [lia| lia| exact ZRx]).
      destruct (eho_splitA _ _ _ _ CH5) as (CEH5 & CEO5).
      assert (BF5 : bytes_at psegs m5 (addr eb + EOFF) (zbytes buf')).
      { eapply bytes_keepsA; [exact KEEP5| exact BFx|]. intros x Hx. rewrite zbytes_lengthA in Hx.
        apply (in_fp_not_outsideFA _ eb RT_PIECE_MAX); [exact EBO2| unfold rlen, RT_PIECE_MAX in *; lia]. }
      rewrite mset_es_twiceA.
      destruct (Z_lt_ge_dec S5r Kr) as [SLT|SGE].
      + (* more to check: the chunk used up the buffered bytes; round the loop to read *)
        assert (MMB : mm = length buf') by (unfold mm in *; unfold rlen in *; lia).
        assert (SB : skipn mm buf' = []) by (rewrite MMB; apply skipn_all).
        rewrite SB.
        assert (EB5 : ro_cells psegs m5 (R + 296) [C8 (wz (addr eb)); C8 (wz EH')]).
        { pose proof (rwc_join _ _ _ _ _
                        (ao_carryK _ _ _ _ _ _ (ao_transK _ _ _ _ _ _ AOx AO5) ESEB2 ltac:(ktacf) ltac:(unfold Wl; djf))
                        CEH5 ltac:(cbn [cells_size csize]; lia)) as H.
          exact (proj1 H). }
        assert (EF5 : ro_cells psegs m5 (R + 288) [C4 (wz fd)])
          by exact (proj1 (ao_carryK _ _ _ _ _ _ (ao_transK _ _ _ _ _ _ AOx AO5) ESF2 ltac:(ktacf) ltac:(unfold Wl; djf))).
        pose proof UA_inflate_call.ica_s5c_proof as W5. unfold UA_inflate_call.ica_s5c_stmt in W5.
        eapply implM_evt.
Local Ltac sp_on ::= fail.
        { apply (W5 (wz UA_inflate_call.ica_ret4) sp1 gp tp t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d
                   ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz EOFF) x0f Fd fcd m5 lo R Kr Qr (addr eb) EH' EOFF S5r fd);
            [exact (L_stk _ _ _ _ _ _ _ ENV5)| lia| exact FC5| lia| lia| exact (SHR m5 ZR5)| exact EF5| exact CEO5
            | exact EB5| lia| lzf| lzf| lzf| lzf| lia| lzf| lzf| lzf| unfold rlp in RLO; lia| exact (L_mi _ _ _ _ _ _ _ ENV5)]. }
Local Ltac sp_on ::= idtac.
        intros ms6 (m6 & -> & CEO6 & FC6 & STK6 & MU6 & WM6 & MI6).
Local Ltac sp_on ::= fail.
        destruct (STEPW st5 m5 m6 [(R + 312, R + 320)] ENV5 MU6 WM6 MI6 ltac:(fw1f) ltac:(hwtf)) as (E6 & FR56 & KP56 & AO56).
Local Ltac sp_on ::= idtac.
        assert (ZR6 : zshR psegs m6 R 40) by (eapply zshR_munch; [exact ZR5| exact MU6| djsf]).
        assert (RQ : rlen (skipn mm q) = rlen q - S5r).
        { rewrite <- EMM. unfold rlen. rewrite length_skipn. lia. }
        eapply (IHR (skipn mm q) EH' (Kr - S5r) (Qr + S5r) st5 m6);
          [ rewrite RQ; lia| rewrite RQ; lia| rewrite RQ; lia| | exact FRM5| exact E6
          | eapply L_ftr; [exact FR5| exact FR56]| eapply keeps_trans; [exact KP5| exact (KO2 _ _ KP56)]
          | eapply AOW; [exact AOQ5| exact AO56| intros x Ho; unfold Wl in Ho; cbn [outside] in Ho |- *; clear - Ho;
                         repeat split; try exact I; lia]
          | eapply ao_carryK; [exact AO56| exact CE5| ktacf| djf]| eapply ao_carryK; [exact AO56| exact CM5| ktacf| djf]
          | apply eho_joinA; [eapply ao_carryK; [exact AO56| exact CEH5| ktacf| djf]| exact CEO6]| lia| exact FC6| exact ZR6
          | exact (wr_at_transport psegs m5 m6 _ _ WE5 WM6)].
        rewrite RQ. rewrite QE at 1. rewrite skipn_skipn. f_equal. lia.
      + (* the last chunk: e_off += k; inflate_call returns 0 *)
        assert (EMQ : mm = length q) by (unfold mm in *; unfold rlen in *; lia).
        assert (SQ : skipn mm q = []) by (rewrite EMQ; apply skipn_all).
        rewrite SQ.
        destruct f as [|f']; [rewrite mexpect_file_0A; apply implM_eunrFA|].
        rewrite mexpect_file_nilA. apply (implM_eret e MON).
        pose proof UA_inflate_call.ica_s5r_proof as W5. unfold UA_inflate_call.ica_s5r_stmt in W5.
        replace S5r with Kr by lia.
        eapply evt_mono.
Local Ltac sp_on ::= fail.
        { apply (W5 (wz UA_inflate_call.ica_ret4) sp1 gp tp t0d t1d t2d (wz (R + 296)) (wz (R + 288)) (wz (R + 304))
                   (wz (shad (R + 288))) (wz (shad (R + 304))) (wz (shad (R + 296))) a1d a2d a3d a4d a5d a6d a7d
                   t3d t4d t5d t6d ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz EOFF) x0f Fd fcd m5 lo R Kr Qr EOFF);
            [exact (L_stk _ _ _ _ _ _ _ ENV5)| lia| exact FC5| lia| lia| exact (SHR m5 ZR5)| exact CEO5| lzf| lzf| lzf
            | lia| lzf| unfold rlp in RLO; lia| exact (L_mi _ _ _ _ _ _ _ ENV5)]. }
Local Ltac sp_on ::= idtac.
        intros msf (mF & -> & CEOF & STKF & MUF & WMF & MIF).
Local Ltac sp_on ::= fail.
        destruct (STEPW st5 m5 mF [(R + 312, R + 320)] ENV5 MUF WMF MIF ltac:(fw1f) ltac:(hwtf)) as (EF & FR5F & KP5F & AO5F).
Local Ltac sp_on ::= idtac.
        unfold Qx. cbv beta iota. apply (implM_eret e MON). apply evt_done.
        assert (RB : rlen (skipn mm buf') = rlen buf' - Kr) by (unfold rlen in *; rewrite length_skipn; lia).
        eapply (CLOSE true (skipn mm buf') EH' st5 mF);
          [ exact FRM5| exact EF| eapply L_ftr; [exact FR5| exact FR5F]| eapply keeps_trans; [exact KP5| exact (KO2 _ _ KP5F)]
          | eapply AOW; [exact AOQ5| exact AO5F| intros x Ho; unfold Wl in Ho; cbn [outside] in Ho |- *;
                         clear - Ho; repeat split; try exact I; lia]
          | eapply ao_carryK; [exact AO5F| exact CE5| ktacf| djf]
          | rewrite MOV1 by lia; eapply ao_carryK; [exact AO5F| exact CM5| ktacf| djf]
          | | | rewrite RB; lia| exact (wr_at_transport psegs m5 mF _ _ WE5 WMF)| exact STKF].
        * apply eho_joinA; [eapply ao_carryK; [exact AO5F| exact CEH5| ktacf| djf]|].
          replace (EH' - rlen (skipn mm buf')) with (EOFF + Kr) by (rewrite RB; lia). exact CEOF.
        * replace (addr eb + EH' - rlen (skipn mm buf')) with (addr eb + EOFF + Z.of_nat mm) by (rewrite RB; lia).
          rewrite zbytes_skipnA. apply bytes_at_skipA; [| rewrite zbytes_lengthA; unfold mm; lia].
          eapply bytes_keepsA; [exact KP5F| exact BF5|].
          intros x Hx. rewrite zbytes_lengthA in Hx. apply (in_fp_not_outsideFA _ eb RT_PIECE_MAX).
          -- exact EBO2.
          -- unfold rlen, RT_PIECE_MAX in *. lia. }
  (* the s2 walks run with inflate_call's frame live: their write of the frame slot sp1 + 0 is taken at the entry sp *)
  assert (STK2 : stk psegs m2 (bv_unsigned sp1) (bv_unsigned sp)).
  { pose proof (stk_of_rw_cells psegs m2 _ _ FRC2) as H. cbn [UA_inflate_call.ica_frame cells_size csize] in H.
    replace (bv_unsigned sp) with (bv_unsigned sp1 + Z.of_nat 112) by lia. exact H. }
  assert (E2sp : env c st2 m2 O2 sp tp lo)
    by (eapply (ret_env addr env frame client LAWS); [exact ENV2| exact E| lia| exact STK2]).
  assert (STEPS : forall my (W : list (Z * Z)),
            munch W m2 my -> wmono psegs m2 my -> mem_inv psegs my ->
            Forall (fun iv => (lo <= fst iv /\ snd iv <= bv_unsigned sp)
                              \/ Exists (fun cv => fst cv <= fst iv /\ snd iv <= snd cv) [(R, R + 320); (MV, MV + 4)]) W ->
            (forall x, outside ((lo, bv_unsigned sp) :: [(R, R + 320); (MV, MV + 4)]) x -> outside W x) ->
            env c st2 my O2 sp1 tp lo /\ frame c st2 st2 m2 my sp [(R, R + 320); (MV, MV + 4)]
            /\ keeps psegs (fp_of addr O2) m2 my /\ agree_outK W (kreg (bv_unsigned sp - 112) R PL) m2 my).
  { intros my W MUx WMx MIx HWF HW.
    assert (MUx' : munch ((lo, bv_unsigned sp) :: [(R, R + 320); (MV, MV + 4)] ++ fp_of addr O2) m2 my).
    { eapply munch_weaken; [| exact MUx]. intros x Hx. apply HW. cbn [outside app] in Hx |- *.
      destruct Hx as (H1 & H2 & H3 & _). repeat split; assumption. }
    destruct (L_cwl c st2 m2 my O2 sp tp lo [(R, R + 320); (MV, MV + 4)] E2sp (CLFs st2) MUx' WMx MIx) as [EY FRY].
    split; [eapply (call_env addr env frame client LAWS); [exact EY| rewrite HS1; lia]|].
    split; [exact FRY|].
    split; [eapply keeps_of_munch; [exact MUx| exact WMx|];
            eapply (apart_writesFA c st2 m2 O2 sp tp lo [(R, R + 320); (MV, MV + 4)]); [exact E2sp| exact (CLFs st2)| exact HWF]|].
    apply ao_munchK. exact MUx. }
  (* after inflate: got = 0, or expect's loop *)
  destruct (Z.eq_dec (rlen outb) 0) as [G0|GP].
  - (* got = 0: expect returns at once *)
    assert (OB0 : outb = []) by (destruct outb as [|ob0 ob1]; [reflexivity| unfold rlen in G0; cbn in G0; lia]).
    destruct fuel as [|fuel']; [rewrite mexpect_file_0A; apply implM_eunrFA|].
    subst outb. rewrite mexpect_file_nilA. apply (implM_eret e MON).
    pose proof UA_inflate_call.ica_s2f0_proof as W2. unfold UA_inflate_call.ica_s2f0_stmt in W2.
    eapply evt_mono.
Local Ltac sp_on ::= fail.
    { apply (W2 (wz UA_inflate_call.ica_ret1) sp1 gp tp t0b t1b t2b a1b a2c a3c a4b a5b a6b a7b t3b t4b t5b t6b
               ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz 0) xmv jk Fb fcb m2 lo R MV S3 rc (st_out st)
               (st_out st - rlen []) (rlen (m_iin z r) - used) (rlen (m_iin z r)) fd (addr (m_obuf z r)));
        [exact (L_stk _ _ _ _ _ _ _ ENV2)| lia| exact FRC2| exact ICC| exact ICR| exact (SHM m2 ZR2 ZS3 ZMV2)| lia
        | unfold rlen; cbn; lia| lzf| unfold rlp in RLO; lia| lia| exact (L_mi _ _ _ _ _ _ _ ENV2)]. }
Local Ltac sp_on ::= idtac.
    intros msf (a1f & a2f & a3f & a4f & mF & -> & CENF & CMVF & STKF & MUF & WMF & MIF).
Local Ltac sp_on ::= fail.
    destruct (STEPW st2 m2 mF [(R + 256, R + 260); (MV, MV + 4)] ENV2 MUF WMF MIF
                ltac:(constructor; [right; constructor; cbn [fst snd]; lia|
                                    constructor; [right; apply Exists_cons_tl; constructor; cbn [fst snd]; lia| constructor]])
                ltac:(hwtf))
      as (EF & FRF & KPF & AOF).
Local Ltac sp_on ::= idtac.
    unfold Qx. cbv beta iota. apply (implM_eret e MON). apply evt_done.
    rewrite <- (mset_es_sameA r1 (MFile fd eb buf) ER1).
    eapply (CLOSE true buf EH st2 mF);
      [ exact FRM2| exact EF| exact FRF| exact (KO2 _ _ KPF)
      | eapply ao_subK; [exact AOF| intros x _ Ho; unfold Wl in Ho; cbn [outside] in Ho |- *; clear - Ho; tauto]
      | exact CENF| | eapply ao_carryK; [exact AOF| exact ESHO2| ktacf| djf]| | lia
      | exact (wr_at_transport psegs m2 mF _ _ WEB2 WMF)| exact STKF].
    + rewrite (ic_moved_usedA (rlen (m_iin z r)) used USED) in CMVF. unfold moved. unfold rlen in CMVF |- *. exact CMVF.
    + eapply bytes_keepsA; [exact KPF| replace (addr eb + EH - rlen buf) with (addr eb + (EH - rlen buf)) by lia;
                            exact ESB2|].
      intros x Hx. rewrite zbytes_lengthA in Hx. apply (in_fp_not_outsideFA _ eb RT_PIECE_MAX).
      * exact EBO2.
      * unfold rlen, RT_PIECE_MAX in *. lia.
  - (* got > 0 *)
Local Ltac sp_on ::= fail.
    assert (GPOS : 0 < rlen outb) by lia.
Local Ltac sp_on ::= idtac.
    destruct (LOOP fuel) as [LR LC].
    rewrite <- (mset_es_sameA r1 (MFile fd eb buf) ER1).
    destruct (list_eq_dec Z.eq_dec buf []) as [B0|BN].
    + (* nothing buffered: read *)
      subst buf.
      replace (EH - rlen []) with EH in ESHO2 by (unfold rlen; cbn; lia).
      pose proof UA_inflate_call.ica_s2fr_proof as W2. unfold UA_inflate_call.ica_s2fr_stmt in W2.
      eapply implM_evt.
Local Ltac sp_on ::= fail.
      { apply (W2 (wz UA_inflate_call.ica_ret1) sp1 gp tp t0b t1b t2b a1b a2c a3c a4b a5b a6b a7b t3b t4b t5b t6b
                 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz 0) xmv jk Fb fcb m2 lo R MV S3 rc (st_out st)
                 (st_out st - rlen outb) (rlen (m_iin z r) - used) (rlen (m_iin z r)) fd (addr (m_obuf z r))
                 (addr eb) EH);
          [exact (L_stk _ _ _ _ _ _ _ ENV2)| lia| exact FRC2| exact ICC| exact ICR| exact (SHM m2 ZR2 ZS3 ZMV2)| lia| lia
          | lzf| exact (proj1 (ebf_joinA _ _ _ _ _ ESEB2 ESHO2))| lzf| lzf| unfold rlp in RLO; lia| lia
          | exact (L_mi _ _ _ _ _ _ _ ENV2)]. }
Local Ltac sp_on ::= idtac.
      intros ms3 (m3 & -> & CE3 & CM3 & FC3 & STK3 & MU3 & WM3 & MI3).
Local Ltac sp_on ::= fail.
      destruct (STEPS m3 [(R + 256, R + 260); (MV, MV + 4); (bv_unsigned sp1, bv_unsigned sp1 + 8)] MU3 WM3 MI3
                  ltac:(constructor; [right; constructor; cbn [fst snd]; lia|];
                        constructor; [right; apply Exists_cons_tl; constructor; cbn [fst snd]; lia|];
                        constructor; [left; cbn [fst snd]; lia| constructor])
                  ltac:(intros x Hx; cbn [outside] in Hx |- *; destruct Hx as (H1 & H2 & H3 & _); repeat split; lia))
        as (E3 & FR3 & KP3 & AO3).
Local Ltac sp_on ::= idtac.
      assert (ZR3 : zshR psegs m3 R 40) by (eapply zshR_munch; [exact ZR2| exact MU3| djsf]).
      eapply (LR outb EH (st_out st - (st_out st - rlen outb)) (addr (m_obuf z r)) st2 m3);
        [ lia| lia| lia| replace (rlen outb - rlen outb) with 0 by lia; reflexivity| exact FRM2| exact E3| exact FR3| exact (KO2 _ _ KP3)
        | eapply ao_subK; [exact AO3| intros x _ Ho; unfold Wl in Ho; cbn [outside] in Ho |- *; clear - Ho HS1; lia]
        | exact CE3| exact CM3
        | eapply ao_carryK; [exact AO3| exact ESHO2| ktacf| djf]| lzf| exact FC3| exact ZR3
        | exact (wr_at_transport psegs m2 m3 _ _ WEB2 WM3)].
    + (* buffered bytes left: memcmp at once *)
      assert (BL : 1 <= rlen buf) by (destruct buf as [|b0 b1]; [contradiction| unfold rlen; cbn; lia]).
      pose proof UA_inflate_call.ica_s2fc_proof as W2. unfold UA_inflate_call.ica_s2fc_stmt in W2.
      eapply implM_evt.
Local Ltac sp_on ::= fail.
      { apply (W2 (wz UA_inflate_call.ica_ret1) sp1 gp tp t0b t1b t2b a1b a2c a3c a4b a5b a6b a7b t3b t4b t5b t6b
                 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz 0) xmv jk Fb fcb m2 lo R MV S3 rc (st_out st)
                 (st_out st - rlen outb) (rlen (m_iin z r) - used) (rlen (m_iin z r)) fd (addr (m_obuf z r))
                 (addr eb) EH (EH - rlen buf));
          [exact (L_stk _ _ _ _ _ _ _ ENV2)| lia| exact FRC2| exact ICC| exact ICR| exact (SHM m2 ZR2 ZS3 ZMV2)| lia| lia
          | lzf| exact (proj1 (ebf_joinA _ _ _ _ _ ESEB2 ESHO2))| lzf| lzf| lzf| unfold rlp in RLO; lia| lia
          | exact (L_mi _ _ _ _ _ _ _ ENV2)]. }
Local Ltac sp_on ::= idtac.
      intros ms3 (m3 & -> & CE3 & CM3 & FC3 & STK3 & MU3 & WM3 & MI3).
Local Ltac sp_on ::= fail.
      destruct (STEPS m3 [(R + 256, R + 260); (MV, MV + 4); (bv_unsigned sp1, bv_unsigned sp1 + 8)] MU3 WM3 MI3
                  ltac:(constructor; [right; constructor; cbn [fst snd]; lia|];
                        constructor; [right; apply Exists_cons_tl; constructor; cbn [fst snd]; lia|];
                        constructor; [left; cbn [fst snd]; lia| constructor])
                  ltac:(intros x Hx; cbn [outside] in Hx |- *; destruct Hx as (H1 & H2 & H3 & _); repeat split; lia))
        as (E3 & FR3 & KP3 & AO3).
Local Ltac sp_on ::= idtac.
      assert (ZR3 : zshR psegs m3 R 40) by (eapply zshR_munch; [exact ZR2| exact MU3| djsf]).
      eapply (LC outb buf EH (EH - rlen buf) (st_out st - (st_out st - rlen outb)) (addr (m_obuf z r))
                 (Z.min (EH - (EH - rlen buf)) (st_out st - (st_out st - rlen outb))) (wz (addr eb + (EH - rlen buf)))
                 st2 m3);
        [ lia| lia| lia| replace (rlen outb - rlen outb) with 0 by lia; reflexivity| reflexivity| reflexivity
        | lia| lia| lia| lia| | exact FRM2| exact E3| exact FR3| exact (KO2 _ _ KP3)
        | eapply ao_subK; [exact AO3| intros x _ Ho; unfold Wl in Ho; cbn [outside] in Ho |- *; clear - Ho HS1; lia]
        | exact CE3| exact CM3
        | eapply ao_carryK; [exact AO3| exact ESHO2| ktacf| djf]| exact FC3| exact ZR3
        | exact (wr_at_transport psegs m2 m3 _ _ WEB2 WM3)].
      eapply bytes_keepsA; [exact KP3| exact ESB2|].
      intros x Hx. rewrite zbytes_lengthA in Hx. apply (in_fp_not_outsideFA _ eb RT_PIECE_MAX).
      * exact EBO2.
      * unfold rlen, RT_PIECE_MAX in *. lia.
Local Ltac sp_on ::= fail.
Qed.

Local Ltac sp_on ::= idtac.

End IcFA.
