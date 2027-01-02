(* SPDX-License-Identifier: MIT *)
(** * GzBS.PGz_openBK0 — word-form call steps for gz_open on gzio's ASan image

    GzA/ImplMAW's pieces ([implMAWk k]: exactly [k] refusal bits) at gz_open's callees, as GzAH/HarnessWI's
    [implMAW_callA0] / [implMAW_callAW] are for a whole call:
    - [wk_bind0] / [wk_bindr]: a 0-bit piece then a [j]-bit one; a [k]-bit piece then a 0-bit one;
    - [implMA_keep]: an implMA stretch whose model paths keep [obsF] also keeps it from its entry config to every
      config it ends in (gz_open's two mallocs before its open: the open's bit is read at the entry's model);
    - [wk_callAu0] / [wk_callAu0k]: a runtime callee ([RtCalleesB.call_contract_Au]) whose action reads no bit, then a
      [j]-bit rest (the [k] variant carries [obsF] from the call's config);
    - [wk_callA0] / [wk_callA0k]: the same for a [call_contract_A] callee;
    - [wk_callAW]: a callee by its word-form [call_contract_AW kf], then a 0-bit rest. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface I_lift.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzH Require Import GzioNodesMF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB WalkB RtCalleesB. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import RzCPSI WPathA ImplMAW. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsBW.
Import ListNotations.
Import ITree.Exc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_PGz_openBK0 () := KReplay.lz_vm "##RhI47Corelib4Init9Datatypes3nat00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit4Spec5Monad1MI4ELinuxProcessSemantics?!s<23Run6config00!tq,7Numbers7BinNums1Z!sD/!u724list!sF?prod00I45stdpp9bitvector;definitions2bv00K!tO=N02!sD=8positive!sKI3!ty<6option00C!v^:5Riscv7Prelude5bvmap!tAG1!xNe1B8RT_iface3rts!xPK5State5Model!y}g3GzB:RtCalleesB@call_contract_Au!t0hA7ImplMAW7wnobi!udTevent00I:!tZdLib5ITree3Exc3exc!vbh!s|+5tpathI!sxiNodes4node!xWk<GzC!xI&sB4obsF!{-p9unwind_ch!t}v5env_A!~I,5Lists7ListDef6Forall00C56Stdlib6ZArith6BinInt1Z2lt!#4>=Z01!#3L15Logic3and!wDg1A6Shadow3acc!z0i6ImageA5bsegs!x6qrng_class!vl>e!sB<3subC!#8l?;bv_unsigned!w=82eq!x9>6modulo!x=@2!w'i2FP4frm0!v~qfdfs_only!#4&iRzCPS:mat_stable!#:<pART!swp7call_ok!s{qrt_ceil!ye3Peano2le00C!s@13Nat3addC!#>{;length!|hrt_frame!}gq:FRAMES_MAX!t}tcredit!~K=add!}_=of_nat!xWtliv!{Jq8LIVE!v]t4ASTA!#@yJ>Riscv!sE+=machine_stat!#>?g!ue/entry_stC!#B0c4GzBS;PGz_openBK02WK7wk_postC!#K|M9cfg_model!#5je!#EH,8i!s-%k!uay8wk_bind0!u+qB!u+'_of_!s2%!u6y;!t'%_keepC!#<x65proj1!sA=2".
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Lemma wk_obsF_fdfs : forall mo1 mo2, obsF mo1 mo2 -> m_fds mo1 = m_fds mo2 /\ m_fs mo1 = m_fs mo2.
Proof. intros mo1 mo2 H. exact H. Qed.

Lemma wk_obsF_refl : forall mo, obsF mo mo.
Proof. intros mo. split; reflexivity. Qed.

Section WK.
Variable RT : rt_sig.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Context {St ptr Cl : Type}.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable addr : ptr -> Z.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).

Local Notation implMAWk := (ImplMAW.implMAWk bsegs nstep obsF).

Local Ltac obs_laws := first [ exact wk_obsF_refl | exact obsF_sym' | exact obsF_trans' | exact Hnobs
                             | exact wk_obsF_fdfs ].

Lemma wk_bind0 : forall j {A B} (x : @M St A) (f : A -> @M St B) s (Q1 : A -> St -> config -> Prop)
    (Q : B -> St -> config -> Prop) c,
  implMAWk 0 x s Q1 c -> (forall a s' c', Q1 a s' c' -> implMAWk j (f a) s' Q c') -> implMAWk j (mbind x f) s Q c.
Proof.
  intros j A B x f s Q1 Q c Hx Hf. change j with (0 + j)%nat.
  exact (ImplMAW.implMAWk_bind bsegs nstep obsF obsF_sym' obsF_trans' Hnobs wk_obsF_fdfs 0 j x f s Q1 Q c Hx Hf).
Qed.

Lemma wk_bindr : forall k {A B} (x : @M St A) (f : A -> @M St B) s (Q1 : A -> St -> config -> Prop)
    (Q : B -> St -> config -> Prop) c,
  implMAWk k x s Q1 c -> (forall a s' c', Q1 a s' c' -> implMAWk 0 (f a) s' Q c') -> implMAWk k (mbind x f) s Q c.
Proof.
  intros k A B x f s Q1 Q c Hx Hf. rewrite <- (Nat.add_0_r k).
  exact (ImplMAW.implMAWk_bind bsegs nstep obsF obsF_sym' obsF_trans' Hnobs wk_obsF_fdfs k 0 x f s Q1 Q c Hx Hf).
Qed.

(** An implMA stretch whose model paths keep [obsF] keeps it from its entry config. *)
Lemma implMA_keep : forall {A} (x : @M St A) s (Q : A -> St -> config -> Prop) c,
  implMA bsegs node nstep obsF x s Q c ->
  (forall tr r mo', tpath nstep (x s) (cfg_model c) tr r mo' -> obsF (cfg_model c) mo') ->
  implMA bsegs node nstep obsF x s (fun a s' c' => Q a s' c' /\ obsF (cfg_model c) (cfg_model c')) c.
Proof.
  intros A x s Q c H Hk Hu. eapply cps_conseq; [exact (H Hu)| intros c0 E; exact E|].
  intros c' (a & s' & mo1 & Hp & Ho & Hq). exists a, s', mo1. split; [exact Hp|]. split; [exact Ho|].
  split; [exact Hq|]. exact (obsF_trans' _ _ _ (Hk _ _ _ Hp) Ho).
Qed.

(** A pure return's paths keep the model. *)
Lemma tpath_ret_keep : forall {X} (x : exc X) mo tr r mo', tpath nstep (Ret x) mo tr r mo' -> obsF mo mo'.
Proof. intros X x mo tr r mo' H. cbn in H. destruct H as (E1 & E2 & E3). subst. apply wk_obsF_refl. Qed.

(** The post of a call, as GzContractsB's call contracts give it. *)
Definition wk_post {A : Type} (Σ : rts RT) (cr : Z) (lv : nat) (O : list (ptr * Z)) (X K : list (Z * Z))
    (O' : A -> list (ptr * Z)) (R : A -> St -> mem -> word -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo : Z)
    (r : A) (s' : St) (cf' : config) : Prop :=
  exists Σ' : rts RT,
    ASTA RT Σ' (fun _ => True)
      (fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
                    s10 s11 c s m lo X K O' R r s' ms'
                  /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms')) cf'
    /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr <= rt_credit RT Σ' /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
    /\ rt_vsh RT Σ' = rt_vsh RT Σ
    /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv)%nat
    /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') O (O' r).

(** A runtime callee whose action reads no bit and whose paths keep the model, then a [j]-bit rest; the rest sees
    [obsF] from the call's config. *)
Lemma wk_callAu0k : forall j {A B : Type} (act : @M St A) (k : A -> @M St B) s Q pc stk fk cr lv O X K O' pre Bs R
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (lo : Z) (Σ : rts RT) (PMc : Model -> Prop) (cf : config),
  call_contract_Au addr env frame cl_live cl_frames RT nstep pc stk fk cr lv O act X K O' pre Bs R ->
  (forall mo, wnobits nstep (act s) mo) ->
  (forall mo tr r mo', tpath nstep (act s) mo tr r mo' -> obsF mo mo') ->
  unwind_ch m ra s0 sp ->
  env_A addr env cl_live cl_frames RT Σ c s m O sp tp lo ->
  pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  Forall (fun '(B, n) => 0 < n -> acc bsegs m B n /\ rng_class RT Σ B n) (Bs c s m sp) ->
  lo <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ m -> call_ok RT Σ m sp lo -> bv_unsigned sp <= rt_ceil RT Σ ->
  (length (rt_frames RT Σ) + fk <= FRAMES_MAX)%nat -> cr <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + Z.of_nat lv <= LIVE_MAX ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc pc m)) cf ->
  (forall r s' cf', wk_post Σ cr lv O X K O' R ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo r s' cf' ->
     obsF (cfg_model cf) (cfg_model cf') -> implMAWk j (k r) s' Q cf') ->
  implMAWk j (mbind act k) s Q cf.
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_PGz_openBK0 ()) [] "##PVp%1p'2p'3g0000S10p200p201g000OS11p,2Stf1O2f2Q!s4'2O2pB1000!s5%3!s,$g001^S12p-0!sC&!s+-g002SS13Q13Q10!s+%g0031S14g003QS15p,3ptrQ13O2O1S16Q14Q15!sR$3O2S17O1S18Q18f=Q16!tO+Cl!tM'41S19g004TS1:g0052S1;Q!s%1g005WS1<O1O1O1S1=O1S1>O1S1?!s7%@O1S1Ag006<Q19Q1:Q1=!sS%!t@%S1BQ1A!s%;!us+S1C!u|5!s+T!uT+Q!tD&8!sQ;f@!sN,!tH6!u%>!s%eg006^Q!w9$7J!w,$!v}&Q1AO2!vd'!v~$Q1B!uK$Q13g007op,2RTO1g009@S1D!v]+Q12g00:6!uK$!y/%!v'&4addrp,3envp,5framep,7cl_livep,9cl_!s;$s!t%$p,5nstepfhfbfaf`f_f^f]fff\f[fZfYfXfWOHQ1Dg00;X!sT'Q15fj!tI$O2fhffO1f0O4i202mopB1120Q1DQ!zx$<nS1E!u7$=dS1FQ15f!wx%O2O1!s~%?:S1Gg00@LS1H!t1,!sR$n!sR+flfjO1f3f2f1f0O8g00A_S1If4f1!|}'i213mo'!tQ$1i221r!s1$2i232t!s2%3!tn%g00C7f8fYfRfXO4g00DN!vjB!vb<f6f8fhf9fafYfWf7O@f^f9fif:fZfRfQfPfOfNfMfLfKO<g00EgQ17!s%$!}t&p-0f0g00FHg00FdS1Jf0O2g00GBS1Kg00G]g00HlS1Lf?f2f1!u$$J?!tM%<!s8%!u{,41xi251Bi261nn2001124000120125126i273patpB0127f^f:fjf;f[O4O3g00KVS1Mf:g00L2g00LOS1NQ1@f\O2fhO2!tg$M9S1O!zc%MSQ!sF%]!s@$N3Q1>O1O2Q1J!su$NQf?!xo$O_f;!s/$Q6f<!s/$RM!u8%>fA!sQ$S^!s6%?fBfbf@O5Q1M!t'&c!t'$U3!sG%@!tU&VHg00Vbg00W9S1P!vo'!v[%WY!sS%AO2O2fo!s:$Y0O2Q1Mfog00ZH!sF%BO2!s;$g00[_g00\<S1QQ1PQ17g00\\!sL%CO2!zq%QfoO1!ss$^!s,%_G!sH%DfCQ1Og00`Yg00a`fhfgfffefdfc!|l0!|j-fVfUfTfS!y>3fJfIfHftfGOSO2fBO5f{!#4o%2g00c6S1Rf~fHfuftfsfrfqfpfmflfkfjfi!tB$!t27JfzfKfI!|R&PQ1Ig00dTS1SfGO1Q1Sf1!uR&eJQ1L!}C,I!|'%+01Bp+01@f}f4!}D${f2O:!#6H-i283cf!}:%8i292s!s2%9!}A%g00faf}f|f{fzfyfxf|!uN'Q1KQ1R!t,%Ifv!uQ-n!uQ+ffe!v]8Kf{fLfJ!uO-Q!uJ,0O1O2O2i2:2c'!{[$:!s+$9i2;1a!s1$;S1TfwfDg00h@!up6f|fzfxQ1TfDfBQ1SfDO1!{%$ia!sA'Rf|fF!wR+ofn!wR&hfg!xn$!x^7HfxfIfGOMfDfC!sT+!yJaxfGfFfEfDf@f?f>f=f<f;f:f9f8f7f6f5f4!#6D$OhQ14Q1EO1!#6k%}!#7?-Q1GQ!#752!wb$!#78+}f{!w#%GO1!#7=&fEQ1SfH!#7P,5i2<3Hp!w?%<!s+$1!s+$2!s+$3O7O;!xs,!t1,!y$0CfL!yC$w!y-&!w%'m!vQ$!vA7Nf~fOfM!y$2J!y$0!xz/!xu%!sU&3!vB'g00kC!tR&AfJ!tN+sfr!tN&lfk!wy$!wi7Lf|fMfK!w5&PS1U!tU&H!|{-S1Vf0O3g00k^Q1UQ!s5%O5i2=1H!td$=!tv5O;i2>2Hk!s4$>i2?2HA!s2$?i2@3Hlv!s3$@i2A3Hcr!s3$Ai2B3Hf!sY%Bi2C5Hceil!s5$Ci2D5Hcal!s5%Di2E4HART!s4$Ei2F3Hms!s3$Fi2G3Hfd!s3$Gi2H3Hfc!s3$Hi2I3Hsp!s3$Ii2J3Hlo!s3$Ji2K2HB!s2$Ki2L2H!sK%Li2M2He!s2$Mi2N3Huw!s3$Ni2O2KP!s2$Oi2P2N!sc%Pi2Q2HC!s2$Qi2R2cf!s2$Ri2S3PM!tV%Si2T2Σ!s2$Ti2U2!tT&Ui2V1!sI%Vi2W1m!s1$Wi2X2!u8&Xi2Y1F!s1$Yi2Z2t6!s2$Zi2[2t5!s2$[i2\2t4!s2$\i2]2t3!s2$]i2^3s1!{?%^i2_3s10!s3$_i2`2s!w}%`i2a2s8!s2$ai2b2s7!s2$bi2c2s!t<%ci2d2s!t<%di2e2s!t<%ei2f2s!t<%fi2g2s!z}%gi2h2a!sn%hi2i2a!sn%ii2j2a!sn%ji2k2a!sn%ki2l2a!sn%li2m2a!sn%mi2n2a!u7%ni2o2a!u6%oi2p2s!s>%pi2q2s!s>%qi2r2t!sb%ri2s2t!sJ%si2t2t!sJ%ti2u2t!x[%ui2v2g!s2%vi2w2!y@&wi2x2r!#7+$xi2y1R!s1$yi2z2B!z2%zi2{3pr!y?%{i2|2O!#3T$|i2}1K!s1$}i2~1X!s1$~i301OpB0130i312!{s%31i322!{r%32i332!{q%33i343st!s3%4i352p!x}$35i361Q!s1$6i371!t[$37i381!sS%8i393act!s3$!xP%5i3:1!}@$3:i3;1j!s1$;o").
Qed.

(** ... without [obsF] for the rest. *)
Lemma wk_callAu0 : forall j {A B : Type} (act : @M St A) (k : A -> @M St B) s Q pc stk fk cr lv O X K O' pre Bs R
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (lo : Z) (Σ : rts RT) (PMc : Model -> Prop) (cf : config),
  call_contract_Au addr env frame cl_live cl_frames RT nstep pc stk fk cr lv O act X K O' pre Bs R ->
  (forall mo, wnobits nstep (act s) mo) ->
  unwind_ch m ra s0 sp ->
  env_A addr env cl_live cl_frames RT Σ c s m O sp tp lo ->
  pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  Forall (fun '(B, n) => 0 < n -> acc bsegs m B n /\ rng_class RT Σ B n) (Bs c s m sp) ->
  lo <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ m -> call_ok RT Σ m sp lo -> bv_unsigned sp <= rt_ceil RT Σ ->
  (length (rt_frames RT Σ) + fk <= FRAMES_MAX)%nat -> cr <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + Z.of_nat lv <= LIVE_MAX ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc pc m)) cf ->
  (forall r s' cf', wk_post Σ cr lv O X K O' R ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo r s' cf' ->
     implMAWk j (k r) s' Q cf') ->
  implMAWk j (mbind act k) s Q cf.
Proof.
  intros j A B act k s Q pc stk fk cr lv O X K O' pre Bs R ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
         s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c lo Σ PMc cf HC NB Huw He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall
         Hceil Hfk Hcr Hlv HA Hk.
  eapply wk_bind0; [| exact Hk].
  apply (implMAWk_of_implMA bsegs nstep obsF); [exact (NB _)|].
  exact (HC ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
            Σ PMc cf Huw He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlv HA).
Qed.

(** A [call_contract_A] callee whose action reads no bit and keeps the model, then a [j]-bit rest with [obsF]. *)
Lemma wk_callA0k : forall j {A B : Type} (act : @M St A) (k : A -> @M St B) s Q pc stk fk cr lv O X K O' pre Bs R
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (lo : Z) (Σ : rts RT) (PMc : Model -> Prop) (cf : config),
  call_contract_A addr env frame cl_live cl_frames RT nstep pc stk fk cr lv O act X K O' pre Bs R ->
  (forall mo, wnobits nstep (act s) mo) ->
  (forall mo tr r mo', tpath nstep (act s) mo tr r mo' -> obsF mo mo') ->
  env_A addr env cl_live cl_frames RT Σ c s m O sp tp lo ->
  pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  Forall (fun '(B, n) => 0 < n -> acc bsegs m B n /\ rng_class RT Σ B n) (Bs c s m sp) ->
  lo <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ m -> call_ok RT Σ m sp lo -> bv_unsigned sp <= rt_ceil RT Σ ->
  (length (rt_frames RT Σ) + fk <= FRAMES_MAX)%nat -> cr <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + Z.of_nat lv <= LIVE_MAX ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc pc m)) cf ->
  (forall r s' cf', wk_post Σ cr lv O X K O' R ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo r s' cf' ->
     obsF (cfg_model cf) (cfg_model cf') -> implMAWk j (k r) s' Q cf') ->
  implMAWk j (mbind act k) s Q cf.
Proof.
  intros j A B act k s Q pc stk fk cr lv O X K O' pre Bs R ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
         s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c lo Σ PMc cf HC NB KP He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil
         Hfk Hcr Hlv HA Hk.
  refine (wk_bind0 j act k s _ Q cf _ (fun a s' c' H => Hk a s' c' (proj1 H) (proj2 H))).
  apply (implMAWk_of_implMA bsegs nstep obsF); [exact (NB _)|].
  apply implMA_keep; [| intros tr r mo' Hp'; exact (KP _ _ _ _ Hp')].
  exact (HC ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
            Σ PMc cf He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlv HA).
Qed.

(** ... without [obsF] for the rest. *)
Lemma wk_callA0 : forall j {A B : Type} (act : @M St A) (k : A -> @M St B) s Q pc stk fk cr lv O X K O' pre Bs R
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (lo : Z) (Σ : rts RT) (PMc : Model -> Prop) (cf : config),
  call_contract_A addr env frame cl_live cl_frames RT nstep pc stk fk cr lv O act X K O' pre Bs R ->
  (forall mo, wnobits nstep (act s) mo) ->
  env_A addr env cl_live cl_frames RT Σ c s m O sp tp lo ->
  pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  Forall (fun '(B, n) => 0 < n -> acc bsegs m B n /\ rng_class RT Σ B n) (Bs c s m sp) ->
  lo <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ m -> call_ok RT Σ m sp lo -> bv_unsigned sp <= rt_ceil RT Σ ->
  (length (rt_frames RT Σ) + fk <= FRAMES_MAX)%nat -> cr <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + Z.of_nat lv <= LIVE_MAX ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc pc m)) cf ->
  (forall r s' cf', wk_post Σ cr lv O X K O' R ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo r s' cf' ->
     implMAWk j (k r) s' Q cf') ->
  implMAWk j (mbind act k) s Q cf.
Proof.
  intros j A B act k s Q pc stk fk cr lv O X K O' pre Bs R ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
         s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c lo Σ PMc cf HC NB He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil
         Hfk Hcr Hlv HA Hk.
  eapply wk_bind0; [| exact Hk].
  apply (implMAWk_of_implMA bsegs nstep obsF); [exact (NB _)|].
  exact (HC ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
            Σ PMc cf He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlv HA).
Qed.

(** A callee by its word-form [call_contract_AW kf], then a 0-bit rest. *)
Lemma wk_callAW : forall (kf : config -> nat) {A B : Type} (act : @M St A) (k : A -> @M St B) s Q pc stk fk cr lv O X
    K O' pre Bs R
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (lo : Z) (Σ : rts RT) (PMc : Model -> Prop) (cf : config),
  call_contract_AW addr env frame cl_live cl_frames RT nstep kf pc stk fk cr lv O act X K O' pre Bs R ->
  env_A addr env cl_live cl_frames RT Σ c s m O sp tp lo ->
  pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  Forall (fun '(B, n) => 0 < n -> acc bsegs m B n /\ rng_class RT Σ B n) (Bs c s m sp) ->
  lo <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ m -> call_ok RT Σ m sp lo -> bv_unsigned sp <= rt_ceil RT Σ ->
  (length (rt_frames RT Σ) + fk <= FRAMES_MAX)%nat -> cr <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + Z.of_nat lv <= LIVE_MAX ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc pc m)) cf ->
  (forall r s' cf', wk_post Σ cr lv O X K O' R ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo r s' cf' ->
     implMAWk 0 (k r) s' Q cf') ->
  implMAWk (kf cf) (mbind act k) s Q cf.
Proof.
  intros kf A B act k s Q pc stk fk cr lv O X K O' pre Bs R ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
         s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c lo Σ PMc cf HC He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk
         Hcr Hlv HA Hk.
  eapply wk_bindr; [| exact Hk].
  exact (HC ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
            Σ PMc cf He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlv HA).
Qed.

End WK.

(** GzAH/HarnessWI's [implMAWk_rt] / [implMAWk_evt] / [implMAWk_ret_evt] (not on this bed), and an evt stretch whose
    continuation starts at one named machine state. *)
Section WKE.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Context {St : Type}.

Local Notation implMAWk := (ImplMAW.implMAWk bsegs nstep obsF).

Local Ltac obs_laws := first [ exact wk_obsF_refl | exact obsF_sym' | exact obsF_trans' | exact Hnobs
                             | exact wk_obsF_fdfs ].

Lemma wk_rt : forall k {A} (act : @M St A) s Q (P : config -> Prop) PMc mo0 c,
  P c -> cps bsegs P (fun c' => exists Σ' Pm', ASTA RT Σ' (pin PMc mo0) Pm' c' /\ implMAWk k act s Q c') ->
  obsF mo0 (cfg_model c) ->
  implMAWk k act s Q c.
Proof.
  intros k A act s Q P PMc mo0 c HP Hc Ho0.
  eapply (ImplMAW.implMAWk_cps bsegs nstep obsF); try obs_laws.
  - eapply cps_conseq; [exact Hc | intros c0 E; subst c0; exact HP | intros c' H; exact H].
  - intros c' (Σ' & Pm' & HA & Hi). split; [| exact Hi].
    destruct (asta_unpin RT Σ' PMc mo0 Pm' c' HA) as [_ Ho]. exact (obsF_trans' _ _ _ (obsF_sym' _ _ Ho0) Ho).
Qed.

Lemma wk_evt : forall k {A} (act : @M St A) s Q Σ PMc mo0 (Pm Pm' : machine_state -> Prop) c,
  mat_stable PMc -> ASTA RT Σ (pin PMc mo0) Pm c -> (forall ms, Pm ms -> evt bsegs Pm' ms) ->
  (forall c', ASTA RT Σ (pin PMc mo0) Pm' c' -> implMAWk k act s Q c') ->
  implMAWk k act s Q c.
Proof.
  intros k A act s Q Σ PMc mo0 Pm Pm' c HM HA Hw Hk.
  destruct (asta_unpin RT Σ PMc mo0 Pm c HA) as [_ Ho0].
  apply (wk_rt k act s Q (ASTA RT Σ (pin PMc mo0) Pm) PMc mo0 c HA); [| exact Ho0].
  eapply cps_conseq; [exact (asta_evt' RT AF Σ (pin PMc mo0) Pm Pm' (pin_mat_stable PMc mo0 HM) Hw)| |].
  - intros c0 H. exact H.
  - intros c' H. exists Σ, Pm'. split; [exact H| exact (Hk c' H)].
Qed.

(** ... the continuation at one named machine state. *)
Lemma wk_evt_eq : forall k {A} (act : @M St A) s Q Σ PMc mo0 (Pm Pm' : machine_state -> Prop) c,
  mat_stable PMc -> ASTA RT Σ (pin PMc mo0) Pm c -> (forall ms, Pm ms -> evt bsegs Pm' ms) ->
  (forall ms' c', Pm' ms' -> ASTA RT Σ (pin PMc mo0) (eq ms') c' -> implMAWk k act s Q c') ->
  implMAWk k act s Q c.
Proof.
  intros k A act s Q Σ PMc mo0 Pm Pm' c HM HA Hw Hk.
  apply (wk_evt k act s Q Σ PMc mo0 Pm Pm' c HM HA Hw).
  intros c' H. destruct H as (H1 & H2 & H3 & H4).
  apply (Hk _ c' H2). split; [exact H1|]. split; [reflexivity|]. split; [exact H3| exact H4].
Qed.

Lemma wk_ret_evt : forall {A} (a : A) (s : St) (Q : A -> St -> config -> Prop) Σ PMc mo0
    (Pm Pm' : machine_state -> Prop) c,
  mat_stable PMc -> ASTA RT Σ (pin PMc mo0) Pm c -> (forall ms, Pm ms -> evt bsegs Pm' ms) ->
  (forall c', ASTA RT Σ (pin PMc mo0) Pm' c' -> Q a s c') ->
  implMAWk 0 (mret a) s Q c.
Proof.
  intros A a s Q Σ PMc mo0 Pm Pm' c HM HA Hw Hk.
  apply (implMAWk_of_implMA bsegs nstep obsF).
  - intros tr r mo' H w. cbn in H |- *. destruct H as (E1 & E2 & E3). repeat split; assumption.
  - exact (implMA_ret_evt RT AF nstep a s Q Σ PMc mo0 Pm Pm' c HM HA Hw Hk).
Qed.

End WKE.
