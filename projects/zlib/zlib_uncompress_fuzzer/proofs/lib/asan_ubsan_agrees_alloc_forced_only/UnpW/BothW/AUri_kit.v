(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP Bytes InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad STree AsanCtrl AsanEmbed AsanProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.LibA Require Import ExecF ITreeA SysStepF.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.BothW Require Import BImg AProto AMalloc_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_AUri_kit () := KReplay.lz_vm "##X^C99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only4LibA5ExecF9footprintI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00C56Stdlib6ZArith6BinInt1Z2le!u:>Z01!tH25Logic2eq!sz>6modulo!s~@2!sd<3add!xT~!xT&3rng!t4{Spec9AsanEmbed4shad!t9~!t9-5shlen!vx=sub!tWz3Lib3Mem5wr_atC:!udyUnpW5BothW4BImg5bsegsC;!t;~!t;$8AUri_kit7CANSEC1:hull_props!|,83and00!tg~!tg;7!tg$lo!tI~!tIAhi!#3p=t!te~!te;=!te$in_arena!tO~!tO;>shad_sub_rang!#6k,!#7o14list02I4!v]&9micromega:ZM!s1';!vr%!u0$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB1I!sFA!vF76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!wX8!t|34K!t|L!su77EnvRing5PExpr!w@8!sI2!#ASG1!tdD3Op203K!v?A!y}=!#BB&2!u#E1!wk<8B!v9&C!{`@CZ!sT$Checker_soundK!#Ba:!{`>bool!#Eu-!sF81!tZA=!tZ0C!{R<4find!#8F;7div_modC!#;p7not!#@><mul!sC=div!sC<=mod_pos_bou!ti>!sM$neg!sM25!uS$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#55M3!#6pJ4!z=>3Pol!{$/!#H@53!~?F7!|YI!~;F5!spI5!tcF5!#BB75False00!ym86eq_ind!#>,~!#>,99shlen_div!}l83and01!#LM~!#LM$8rng_sub'!wpE4!vD~!vD<wr_at_sub!#3\59SatDivModCZ_!}X$onneg!s,&!sWCdiv!sW1!wN84True!wO|3Lib9LiaTuning9zify_done!~HK5!sOK7".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* [comment removed for export] *)
(* [comment removed for export] *)

Notation MA := (Monad.M APS).

(* [comment removed for export] *)
Section CANSEC1. Context {rc : runConstT}.
Definition implMA {A} (RNG : footprint) (c : MA A) (s : APS)
    (Q : A -> APS -> footprint -> machine_state -> Prop) (ms : machine_state) : Prop :=
  implS bsegs RNG (c s) (epostF (fun p => Q (fst p) (snd p))) ms.

Section ImplMA.

(* [comment removed for export] *)
Lemma implMA_fold : forall {A} RNG (c : MA A) s Q ms,
  implS bsegs RNG (c s) (epostF (fun p => Q (fst p) (snd p))) ms -> implMA RNG c s Q ms.
Proof. intros. exact H. Qed.
Lemma implMA_unfold : forall {A} RNG (c : MA A) s Q ms,
  implMA RNG c s Q ms -> implS bsegs RNG (c s) (epostF (fun p => Q (fst p) (snd p))) ms.
Proof. intros. exact H. Qed.

Lemma implMA_ret : forall {A} RNG (a : A) (s : APS) (Q : A -> APS -> footprint -> machine_state -> Prop) ms,
  evtF bsegs RNG (Q a s RNG) ms -> implMA RNG (mret a) s Q ms.
Proof. intros A RNG a s Q ms H. unfold implMA, mret. apply implF_ret_ok. exact H. Qed.

Lemma implMA_unr : forall {A} RNG (s : APS) (Q : A -> APS -> footprint -> machine_state -> Prop) ms,
  implMA RNG (munr (A:=A)) s Q ms.
Proof. intros. unfold implMA, munr. apply implF_ret_unr. Qed.

Lemma implMA_bind : forall {A B} RNG (ma : MA A) (f : A -> MA B) (s : APS)
    (Q1 : A -> APS -> footprint -> machine_state -> Prop) (Q : B -> APS -> footprint -> machine_state -> Prop) ms,
  implMA RNG ma s Q1 ms ->
  (forall a s' RNG' ms', Q1 a s' RNG' ms' -> implMA RNG' (f a) s' Q ms') ->
  implMA RNG (mbind ma f) s Q ms.
Proof.
  intros A B RNG ma f s Q1 Q ms Hm Hf. unfold implMA, mbind in *.
  eapply implF_ebind; [exact Hm|]. intros [a s'] RNG' ms' H. cbn in *. apply Hf. exact H.
Qed.

Lemma implMA_mono : forall {A} RNG (ma : MA A) (s : APS) (Q Q' : A -> APS -> footprint -> machine_state -> Prop) ms,
  implMA RNG ma s Q ms -> (forall a s' RNG' ms', Q a s' RNG' ms' -> Q' a s' RNG' ms') -> implMA RNG ma s Q' ms.
Proof.
  intros A RNG ma s Q Q' ms H HQ. unfold implMA in *. eapply implF_epost_mono; [exact H|]. intros [a s'] RNG' ms'; cbn; auto.
Qed.

(* [comment removed for export] *)
Lemma implMA_evtF : forall {A} RNG (ma : MA A) (s : APS) (Q : A -> APS -> footprint -> machine_state -> Prop) P ms,
  evtF bsegs RNG P ms -> (forall ms', P ms' -> implMA RNG ma s Q ms') -> implMA RNG ma s Q ms.
Proof. intros A RNG ma s Q P ms H K. unfold implMA in *. eapply implF_evtF; eauto. Qed.

Lemma implMA_from_evtF : forall {A} RNG (ma : MA A) (s : APS) (Q : A -> APS -> footprint -> machine_state -> Prop) ms,
  evtF bsegs RNG (fun ms' => implMA RNG ma s Q ms') ms -> implMA RNG ma s Q ms.
Proof. intros A RNG ma s Q ms H. eapply implMA_evtF; [exact H|]. cbv beta. intros ms' H'; exact H'. Qed.

(* [comment removed for export] *)
Lemma implMA_post_evtF : forall {A} RNG (ma : MA A) (s : APS) (Q Q' : A -> APS -> footprint -> machine_state -> Prop) ms,
  implMA RNG ma s Q' ms ->
  (forall a s' RNG' ms', Q' a s' RNG' ms' -> evtF bsegs RNG' (Q a s' RNG') ms') ->
  implMA RNG ma s Q ms.
Proof.
  intros A RNG ma s Q Q' ms H HQ. unfold implMA in *. eapply implF_epost_evtF; [exact H|]. intros [a s'] RNG' ms'; cbn; auto.
Qed.

Lemma implMA_get : forall RNG (s : APS) (Q : APS -> APS -> footprint -> machine_state -> Prop) ms,
  evtF bsegs RNG (Q s s RNG) ms -> implMA RNG mget s Q ms.
Proof. intros. unfold implMA, mget. apply implF_ret_ok. exact H. Qed.
Lemma implMA_upd : forall RNG f (s : APS) (Q : unit -> APS -> footprint -> machine_state -> Prop) ms,
  evtF bsegs RNG (Q tt (f s) RNG) ms -> implMA RNG (mupd f) s Q ms.
Proof. intros. unfold implMA, mupd. apply implF_ret_ok. exact H. Qed.

(* [comment removed for export] *)
Lemma implMA_mwhen_false : forall RNG (mu : MA unit) s Q ms,
  evtF bsegs RNG (Q tt s RNG) ms -> implMA RNG (mwhen false mu) s Q ms.
Proof. intros. unfold mwhen. apply implMA_ret. exact H. Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma implMA_alift : forall {R} RNG (t : AM R) (s : APS) (Q : R -> APS -> footprint -> machine_state -> Prop) ms,
  aps_atop s = ATOP ->
  implS bsegs RNG (aembed ATOP t) (epostF (fun r RNG' ms' => Q r s RNG' ms')) ms ->
  implMA RNG (alift t) s Q ms.
Proof.
  intros R RNG t s Q ms AT H. unfold implMA, alift. rewrite AT. eapply implF_ebind; [exact H|].
  intros r RNG' ms' HQ. apply implF_ret_ok. cbn. apply evtF_done. exact HQ.
Qed.

(* [comment removed for export] *)
Lemma implMA_amalloc : forall RNG n (s : APS) (Q : option AsanCtrl.aptr -> APS -> footprint -> machine_state -> Prop) ms,
  aps_atop s = ATOP ->
  implS bsegs RNG (aembed ATOP (AsanCtrl.amalloc ATOP (aps_resv s) (aps_m s) n))
        (epostF (fun (r : astate * option AsanCtrl.aptr) RNG' ms' => Q (snd r) (aset_m (fst r) s) RNG' ms')) ms ->
  implMA RNG (amalloc_M n) s Q ms.
Proof.
  intros RNG n s Q ms AT H. unfold amalloc_M.
  eapply (implMA_bind RNG mget _ s (fun s0 s' RNG' ms' => s0 = s /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
  { apply implMA_get. apply evtF_done. repeat split; reflexivity. }
  cbv beta. intros s0 s' RNG1 ms1 (-> & -> & -> & ->).
  eapply (implMA_bind RNG (alift _) _ s (fun x s' RNG' ms' => s' = s /\ Q (snd x) (aset_m (fst x) s) RNG' ms')).
  { apply implMA_alift; [exact AT|]. rewrite AT. eapply implF_epost_mono; [exact H|]. cbv beta. intros; split; [reflexivity| assumption]. }
  cbv beta. intros x s2 RNG2 ms2 [-> H2].
  eapply (implMA_bind RNG2 (mupd _) _ s (fun _ s' RNG' ms' => s' = aset_m (fst x) s /\ RNG' = RNG2 /\ ms' = ms2)).
  { apply implMA_upd. apply evtF_done. repeat split; reflexivity. }
  cbv beta. intros [] s3 RNG3 ms3 (-> & -> & ->).
  apply implMA_ret. apply evtF_done. exact H2.
Qed.

Lemma implMA_afree : forall RNG p (s : APS) (Q : unit -> APS -> footprint -> machine_state -> Prop) ms,
  aps_atop s = ATOP ->
  implS bsegs RNG (aembed ATOP (AsanCtrl.afree (aps_m s) (Some p)))
        (epostF (fun (st' : astate) RNG' ms' => Q tt (aset_m st' s) RNG' ms')) ms ->
  implMA RNG (afree_M p) s Q ms.
Proof.
  intros RNG p s Q ms AT H. unfold afree_M.
  eapply (implMA_bind RNG mget _ s (fun s0 s' RNG' ms' => s0 = s /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
  { apply implMA_get. apply evtF_done. repeat split; reflexivity. }
  cbv beta. intros s0 s' RNG1 ms1 (-> & -> & -> & ->).
  eapply (implMA_bind RNG (alift _) _ s (fun x s' RNG' ms' => s' = s /\ Q tt (aset_m x s) RNG' ms')).
  { apply implMA_alift; [exact AT|]. eapply implF_epost_mono; [exact H|]. cbv beta. intros; split; [reflexivity| assumption]. }
  cbv beta. intros x s2 RNG2 ms2 [-> H2].
  apply implMA_upd. apply evtF_done. exact H2.
Qed.

(* [comment removed for export] *)
Lemma aps_m_aset_m : forall st s, aps_m (aset_m st s) = st. Proof. reflexivity. Qed.
Lemma aps_so_aset_m : forall st s, aps_so (aset_m st s) = aps_so s. Proof. reflexivity. Qed.
Lemma aset_m_aset_m : forall st st' s, aset_m st (aset_m st' s) = aset_m st s. Proof. reflexivity. Qed.
Lemma aset_m_eta : forall s, aset_m (aps_m s) s = s. Proof. intros [a b c]; reflexivity. Qed.

(* [comment removed for export] *)
Definition aps_rest (s : APS) := (aps_so s, aps_resv s, aps_atop s).      (* [comment removed for export] *)
Lemma aps_rest_aset_m : forall st s, aps_rest (aset_m st s) = aps_rest s. Proof. reflexivity. Qed.
Lemma aps_so_of_rest : forall s' s, aps_rest s' = aps_rest s -> aps_so s' = aps_so s.
Proof. intros s' s H. exact (f_equal (fun x => fst (fst x)) H). Qed.
Lemma aps_resv_of_rest : forall s' s, aps_rest s' = aps_rest s -> aps_resv s' = aps_resv s.
Proof. intros s' s H. exact (f_equal (fun x => snd (fst x)) H). Qed.
Lemma aps_atop_of_rest : forall s' s, aps_rest s' = aps_rest s -> aps_atop s' = aps_atop s.
Proof. intros s' s H. exact (f_equal snd H). Qed.
(* [comment removed for export] *)
Definition aps_ok (L : alayout) (s : APS) : Prop := aresv_ok L (aps_resv s) /\ aps_atop s = ATOP.
Lemma aps_ok_rest : forall L s' s, aps_rest s' = aps_rest s -> aps_ok L s -> aps_ok L s'.
Proof. intros L s' s H [R A]. split; [rewrite (aps_resv_of_rest _ _ H); exact R| rewrite (aps_atop_of_rest _ _ H); exact A]. Qed.
Lemma aps_ok_resv : forall L s, aps_ok L s -> aresv_ok L (aps_resv s). Proof. intros L s [R _]; exact R. Qed.
Lemma aps_ok_atop : forall L s, aps_ok L s -> aps_atop s = ATOP. Proof. intros L s [_ A]; exact A. Qed.
(* [comment removed for export] *)
Lemma aresv_ok_rest : forall L s' s, aps_rest s' = aps_rest s -> aresv_ok L (aps_resv s) -> aresv_ok L (aps_resv s').
Proof. intros L s' s H R. rewrite (aps_resv_of_rest _ _ H). exact R. Qed.

End ImplMA.

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma shlenE : forall L, shlen L = L / 8.
Proof. intros. unfold shlen. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.
Lemma shlen_nshad : forall n, shlen (n + 7) = nshad n.
Proof. intros. reflexivity. Qed.

(* [comment removed for export] *)
Lemma ablock_shadow_block : forall m A n,
  ablock_shadow m A n -> A mod 8 = 0 -> 0 <= A -> 0 <= n -> A + n <= 2^64 -> shadow_block m A n.
Proof.
  intros m A n H HA A0 N0 AN. split; [exact HA|]. split; [exact A0|]. split; [exact N0|]. split; [exact AN|].
  split. { rewrite shad_div. unfold ASHOFF. Z.div_mod_to_equations. lia. }
  split. { rewrite shad_div, nshad_div. unfold ASHOFF. Z.div_mod_to_equations. lia. }
  intros s Hs. unfold ablock_shadow in H.
  specialize (H (s - shad A) ltac:(lia) ltac:(rewrite nshad_div in Hs; Z.div_mod_to_equations; lia)).
  replace (shad A + (s - shad A)) with s in H by lia. rewrite H. reflexivity.
Qed.

Lemma ablock_unpoisoned : forall m A n,
  ablock_shadow m A n -> A mod 8 = 0 -> 0 <= A -> 0 <= n -> A + n <= 2^64 -> unpoisoned m A (A + n).
Proof. intros. apply shadow_block_unpoisoned. apply ablock_shadow_block; assumption. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

Definition hull_lo (A : Z) : Z := A - A mod 64 - 64.
Definition hull_hi (A n : Z) : Z := A + n + (- (A + n)) mod 64 + 64.

Lemma hull_props : forall A n, 0 <= n ->
  hull_lo A <= A /\ A + n <= hull_hi A n /\ hull_lo A mod 64 = 0 /\ hull_hi A n mod 64 = 0
  /\ A - 128 < hull_lo A /\ hull_hi A n < A + n + 128.
Proof. intros A n Hn. unfold hull_lo, hull_hi. Z.div_mod_to_equations. lia. Qed.

(* [comment removed for export] *)
Lemma hull_in_arena : forall A n RLO RHI, 0 <= n ->
  RLO mod 4096 = 0 -> RHI mod 4096 = 0 -> RLO + 64 <= A -> A + n + 64 <= RHI ->
  RLO <= hull_lo A /\ hull_hi A n <= RHI.
Proof. intros A n RLO RHI Hn R1 R2 R3 R4. unfold hull_lo, hull_hi. Z.div_mod_to_equations. lia. Qed.

Lemma shad_sub_range : forall RLO RHI lo hi,
  RLO <= lo -> lo <= hi -> hi <= RHI -> RLO mod 8 = 0 -> lo mod 8 = 0 -> hi mod 8 = 0 -> RHI mod 8 = 0 ->
  shad RLO <= shad lo /\ shad hi <= shad RHI /\ shad lo <= shad hi
  /\ shad hi - shad lo = (hi - lo) / 8 /\ shad RHI - shad RLO = (RHI - RLO) / 8.
Proof. intros. rewrite !shad_div. Z.div_mod_to_equations. lia. Qed.

Lemma shlen_div : forall L, shlen L = L / 8.
Proof. intros. unfold shlen. rewrite Z.shiftr_div_pow2 by lia. reflexivity. Qed.

Lemma wr_at_sub : forall m s n s' n', wr_at bsegs m s n -> s <= s' -> 0 <= n' -> s' + n' <= s + n -> wr_at bsegs m s' n'.
Proof.
  intros m s n s' n' (A & B & W) H1 H2 H3. split; [lia|]. split; [lia|]. intros i Hi.
  replace (s' + i) with (s + (s' - s + i)) by lia. apply W. lia.
Qed.

(* [comment removed for export] *)
Lemma block_hull : forall (RNG : footprint) m A n RLO RHI,
  0 <= n -> RLO mod 4096 = 0 -> RHI mod 4096 = 0 -> RLO + 64 <= A -> A + n + 64 <= RHI -> 64 <= A ->
  rng RNG (shad RLO) (shlen (RHI - RLO)) -> wr_at bsegs m (shad RLO) (shlen (RHI - RLO)) ->
  rng RNG (shad (hull_lo A)) (shad (hull_hi A n) - shad (hull_lo A))
  /\ wr_at bsegs m (shad (hull_lo A)) (shad (hull_hi A n) - shad (hull_lo A))
  /\ hull_lo A <= A /\ A + n <= hull_hi A n /\ hull_lo A mod 64 = 0 /\ hull_hi A n mod 64 = 0 /\ 0 <= hull_lo A /\ hull_hi A n <= RHI.
Proof.
  ltac2:(KReplay.run1z (kr_t_AUri_kit ()) [] "#&&0p%1p%2p%3p%4p%5p'2p'3g0000g001\S10g002?S11g002]S12Q!s%1g003BS13O1O1S14O1S15O1S16!s7%7O1O1g003gQ10Q11Q15O1O1O1pB1!t3%4IS18Q!s%'g004gS19g005CS1:f2O2S1;g005aS1<!sH%6;S1=f2g006[S1>Q!tc4Q17O1S1?!t9%!s$%S1@O2Q1:O3S1AQ1AQ!t3$79S1Bf4Q1>!sZ&CO2f6O2Q19Q1BQ1Bf7!s5%CO2f4!s>&Cf8O2g007VS1Df;g009<S1Ef7!ua$:gS1Fg00<SS1Gf6f7O2O1O3g00=0S1Hg00>US1If;Q1Ef8O1Q1FQ1Gf7f8!sO$4g00@Bf;f:f7!s\$B@S1J!t|%B[S1Kf;O1f;O2Q!s<$Q1!sR$O2S1Lg00DVS1M!s7'N!sK&<!vz$=Q!sb%!uB$!v#$!sC1N!s?0g00FQS1OQ1Gf;!v=$?O1S1PO2!sm&O2Q1O!s\$BQ1LQ1PO2!s$/!tl'Kf<O1f<!t}/<f;O2S1QQ1M!s2'R!tx5<!tx=R!s?2!ts$<Q!tk'<!tk+R!tk$Q!tk2!sZ$Df?Q1EQ1Kf=!y4%SQ1G!s8$Mf=f<O2S1TO1Q1SO2S1U!t7&HQ1If>Q1SQ1UO4!uY,=O1f=!uY/!sh$Q1T!uM5=!uM=T!s?29Q1:!to'!z7%Tf:!w+1O2f0!tR&>O1f>!tR/?f>O2S1VQ1M!s2'W!t^5?!t^=W!w,7?!w,+?!w,+W!w,$V!w,7!tX$@f?O2S1XQ1M!s2'Y!tX5@!tX=Y!tX7@!tX+@!tX+Y!tX$X!tX0!x]&C!x]&A!x]%Z!x],Af@O2S1[O1Q1ZO2S1\!x]/BQ1ZQ1\!x]/AO1fA!uW/!sh$Q1[!uK5A!uK=[!x]:A!x]+[f>!x]:BfB!tP%M!s/%!tG5C!tG=MfCfBO2S1]!vu7C!vu+C!vu+]!#5b%!s^$!v{5!tE-D!tE?DfCO2S1^!tE7D!tE+D!tE+^!tE&!s^$!tE-!x@&!x-%KfE!x@%_!x@,EfDO2S1`O1Q1_O2S1a!x@/FQ1_Q1a!x@/EO1fEO!x@-!sh$Q1`!uX5E!uX=`!x@:E!x@+`fB!x@7!t,-F!v_?GfFO2S1b!v_7G!v_+G!v_+b!v_&!s^$!v_3!s~-HfGO2S1c!s~7H!s~+H!s~+c!s~&!s^$!s~+!w]&K!w]&I!w]%d!w],IfHO2S1eO1Q1dO2S1f!w]/JQ1dQ1f!w]/IO1fIO!w]-!sh$Q1e!u93!sQ$!vV;e!w]:I!w]+efF!w]@MfJ!tV%!v=5K!v=+K!v=+MfKfJO2!vC&!s2&!vC/!s`$L!s`+L!s`-LfK!s`+!s2&P!v{-O!v{&M!v{%g!v{,MfLO2S1hO1Q1gO2S1i!v{/NQ1gQ1i!v{/MO1fMO!v{-!sh$Q1hO!v{4M!v{=h!v{:M!v{+hfJ!v{7!uz$N!uz+N!uz-OfN!uz+!s2&!uz$g00FmfPfOfNf!vH$fJ!y$$9!tH%fNQ1KfP!tG+MfPfOO2fM!v^+9fOQ1KfQ!sI-QfPO2f!#A`&DfT!w#&R!w#%j!w#,RfQO2S1kO1Q1jO2S1l!w#/SQ1jQ1l!w#/RO1fR!w#/!sh$Q1k!w#5R!w#=k!w#:R!u;+kfO!w#79fQQ1KfS!uc-TfSO2fQ!vh$HnfSfRQ1KfUO1Q1MfUfTO2S1mf1!tI$!#H_+K0S1ng00KPS1og00L<S1pg00LhS1q!sI%MQS1r!s1%N:S1sQ!s%$g00NYS1t!vi%uO1S1vO2S1wQ!s^$Q!sY$Q1uO2S1x!s:1sQ!s]$2S1y!s9'tO2S1zO3S1{O3S1|O3g00O8S1}!uF$OdS1~Q1o!#H:%PDS20!s5$g00PdS21!tm%QBS22Q18f2O2S23f1Q!s@+`S24Q18O1f3Q!sJ%4O2S25O4O4g00R>S26!sF$g00R\S27g00S@S28!s;'SkS29g00TJS2:Q2:g00TjS2;g00UJS2<Q!sQ&Q29Q!sG$Q!sB%nS2=!tR%VYS2>!s1%W<S2?!s1&_S2@Q2@Q!#M}%2AO2S2BQ!sF$!s>+2S2C!uq$XDS2D!sC&12!sC+E!u<$XkS2FO7g00YKS2GQ2:O1Q27!ti7Q!u$9Q!t{$!t-'3O2S2HQ2DQ2BO4Q2FO7Q!s}^g00YmS2I!t&$:O2S2J!t&$C!t&4!tj@!t_%E!s[&S2KO8O8O8g00ZP!s^,;O2S2Lg00[2f0f2g00[dg00\>S2Mg00\^S2!~w$<Q!s6$]>f0f2O2Q2NO3dg00]j!tu%f1O3O4S2Oi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__x2!s4$4i254__x3!s4$5i264__x4!s4$6!}V/!#3a%3f2O2f!~H%f1!#Q`':!s0&f3!{2%P!#S}$!s+2123!s+$4!s+$5!s+$6f0fVfUQ1MfVfUO2S2QQ1KfVO1fCfGfRO7i277__arith!uE$7f0g00^IS2RfSQ1>Q15O1S2S!}T$^jS2T!#5+%2SQ1:O3S2UO1S2V!s<%fTQ1Bg00_CS2WQ2Sg00_`S2XfTQ2S!#7g$=!s2&S2YO2O3!#V@'`=S2Z!sB&Q1OQ1:!sM&[!#6/,=fU!s<&\!sL%2\!t#&!sn,dS2]!sM&!sH$S!zA&^!sn$!s7%=fV!sn&_!w&%2_!sL$!sn-aKS2`!sM&Q2U!ul'XfW!s`&a!uv$!sV+b1S2b!sC&!sV,1=fX!sV&cfX!sU'Q2X!s=&!sJ&Y!s3+2RQ1Mf\f[O2S2dQ1CO2S2eQ!w=+1C!w=&fO1S2g!s<'Mf]f\O2S2hQ1BQ2WQ1CQ2XQ2!#=o$!w>$!s3,!tU'S2iQ2Z!s>'S2j!w>&!s4%k!w>/Q1Mf^f]O2S2l!sF&m!v~&m!s|&!sz'nQ2]Q!sL+o!sz$C!wJ&p!wJ&1C!sz&_f^O2S2q!sT&r!wT&r!wT0S2sQ2`Q!sL+tQ2f!wV+Q1Mf`f_O2S2u!#<S+!s_'vQ2bQ!s?&S2w!s_,!tM%af`O2S2x!s_%2x!s_,y!v]$!s?%S2z!sY,bfaO2S2{!s@&|!w{'Kfc!#>=%S2}Q!w`,KfdO1!w[0!s9'!w_+!s70!tQ,~Q2Z!sB/S30Q!w\3Kfe!sD+!#BY%31!wW132Q2]!sP13Q!wP3Kff!sD+!#3}%34!wK135Q2`!sP16!wO1Kfg!#A8-!s^'7Q2b!sC/S38!wN1Kfh!sA+9!s5&!se,:!t&&!sJ,;!s_,i!s;+!tT%RfgQ1@O2S3=!|B-@!|B%3>O1S3?!#4Y%!|8+@Q2Xfh!s]$!#4O$!s2'!tR,@Q2Z!s=&S3A!|5'!s4$B!#4M/i!s<&C!wR&C!sq&!so'DQ2]!sK+E!so$!tk$2S3F!wX'@Q1=fj!sJ&G!wS&G!wS2HQ2`!sK+IQ3>!#4O+kQ!#dS'!sT'JQ2b!s>&S3K!sT,1=fl!s<$fl!sS,LQ2X!s=&S3M!sM&m!s6&N!w,&o!s6&OQ!vo+p!vo0p!vo-p!vo4PQ2Z!s=&S3QQ!vd2q!s?&R!vd&R!vd2SQ2]!sK+TQ!vY2r!s?&U!vY&U!vY2VQ2`!sK+W!vY0s!vY5XQ2b!s>&S3Y!vY0t!vY%t!sS,ZQ2X!s=&S3[!sM&u!s6&\Q18!s%4nQ1og00bWS3]Q!#HW&cCS3^!s1&l!s-%dM!#D1&3_!#H,,sQ1vO1O1S3`O2O3!#HM&!#Hj'xQ!so$Q3_Q1yO3S3aO3O3O3Q!t<'!sr,3`O1S3bO2!s?&!s_,w!t#,x!sm$!sh$1pQ1{Q1}!xG$2Q!#I,'S3cQ!#I'%!#Hd$!s+72Q18f5O2S3df5Q!#I$%O4f5Q25!s,%!s9+1!sZ03O2S3ef2!sG,O4Q!#IH%!#F%;7!#I&9dkS3f!#G[U!#FW$!xC$gg00eOS3hQ2J!#F#%O6S3i!#FaI!#Ir'!#IX%1S3jO2S3kQ3hQ!#Jc&f6S3l!wS$g!#I#&6!x\$2CO3!tC'8!#I#C!#J=VJg00fYS3m!uk&2SO2S3n!#I>1g00g@S3o!t/WQ2DQ2H!#IZ&3p!#J2C3mQ!tO+O7O8S3q!uqZ!xjW3nQ!xZ3r!xZI!xB-Q!x=&n!#OF,2!#P%,3sO1!xO%HO3S3t!xRM!vZ@C!u10S3u!#NFK!s^1v!#NF$O8Q2LQ2O!#M>$!#M2$!#M%$!#Ly$!#Lq$!#Li$!#La$i284__x!s4%8Q!#5b13>g00gdS3w!#6M&x!#9P%3!#9P'f5O2f!#9@,Q!#J=%;Q1Of2!#J&/S3yQ2UQ!st,z!st&5!st&2Sf6O2!#3X${!sw+!sJ%4!#>p%|Q3|!s?%!s+8!#N27!s+$8S3}f0f2fNfwf1fMf7fRfSftO9!#M}$i292r3!s2$9i2:2q!s2%:i2;3H2!s3%;i2<3H22!s3$<i2=3H!w$&=i2>3H!w;&>i2?3H1!t#%?i2@2r!sY%@i2A2q!s2%Ai2B3H18!s3$Bi2C3H17!s3$Ci2D3H16!s3$Di2E3H15!s3$Ei2F3H14!s3$Fi2G2r!tM%Gi2H2q!s2%Hi2I3H1!u$%Ii2J3H1!tA%Ji2K3H1!sM%Ki2L3H1!u$%Li2M2H!u#%Mi2N2r!s>%Ni2O2q!s2%Oi2P2H!t~%Pi2Q2H!t}%Qi2R2H!t|%Ri2S2H!t{%Si2T2H!tz%Ti2U1r!s1$Ui2V1q!s1$Vi2W2H!tw%Wi2X2H!tv%Xi2Y2H!tu%Yi2Z2H!tP%Zi2[1H!s1$[!#IY%UO1!#OG%V!#IV+V!#IV'2S!#F&%V!sN&!#IV'!s7,!zx,Z!s?/Q!#RF0Q1KfW!sA&S3~!#A>%~!{G0!#IM%!sM'Q!#R@0Q1KfX!sh'40!#AB$40!#AB/!#IG%!sM'!#RE-Q1KfY!s>'!#AF+!#IA%Y!sX4!t?%Z!sX+!s2$!s\,X!sD1!sV'[!s8-2eQ2iQ2jQ2nQ2oQ2sQ2tQ2vQ2wQ2yQ!#NA$!#N,%}Q2~Q30Q32Q33Q35Q36Q37Q38Q3:Q!#J=$!#J-$3=Q3@Q3AQ3DQ3EQ3HQ3IQ3JQ3KQ3LQ!#F[$!#FQ$3OQ3PQ3QQ3SQ3TQ3VQ3WQ3XQ3YQ3ZQ!#CR$!#CH7!#@|@3!#@`,!s8$3ef5Q3dO4!#@h$!#@S&!#@QXQ!#@L]CO2S41!#:k242!#@GN15O2S43!#:v241!#:v+2A!#:i&!s8'3jO1S44O2S45!#@MM!#=|\!#=6I!u>%!#<[j45!#;{046!su+!#<-\!#;~82f!#;'+47!#:_%2!#Vq'f5!#;'$!}C+3yQ!#;R'4Q!#;A35!~M$!#;>\48f0f@fNf?Q1KfyO1fMfEfRfSfb!#;C&!s+$!s2%:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#7Z$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$!wB%P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$!#8n$m!#8j12Q!#8f/2Q!#8b,!s3+!#8^-!s;&!#8Z3MfWfVO2S49!#7u%:!#8_$4:!#8_3!sI&!#8[3MfXfWO2S4;!si&<!#8`%<!#8`3!sI&!#8\0MfYfXO2S4=!#8a6!s<'!#8]/MfZfYO2S4>!sC%4>!#8^-!s<'!sS+[fZO2S4?!#8_~!#8_~!#8_H!#tJ%!#RF>!#90+3d!#902!#RT,!#9'[!#82P2@Q14O1S4@O2S4A!#8:;2@Q!#K}+!s8+jO1S4BO2S4C!#8:~!#8:SA!#8:o!#Mo0!#87l48f0fGfNfFQ1MfyfxO2fMfLfRfSf^!#6K~!#6K~!#6KGfR!#6J0fS!#6I-fS!#6H+!s2+!#6G,!s:&!#6F/2Y!#62$2Y!#622!#s{&!#61-!#sf$9Q2\!#5u2!#sa&!#rq-V!#5j5!#sA31=!#r|%fW!sM,a!sh$cQ!#5E~!#5E~!#5EI2!#5E=!#5h+!s603!#GL%!#GB\!#_jJB!#Z63g!#4p+!#F>$S4D!#FA+4O2S4E!#4}~!#4}R!u9%!#4}kE!#F91F!#5$l3}f0f9fNfvf8fMf>fRfSfs!#4y~!#4y~!#4yDO;!#40&EfSO1!$9M%UO1O1S4GO!$8e'EQ1mO1S4HQ1E!$7{&!s@$4GQ4HO!$8y-GQ4HQ!sb$2XQ1GQ1m!sy'!#^>%3!sP,!ss%!tK&!sX'fRfS!sR+!#l+$!tW-fT!tu+V!tu%!$BZ,EQ2QO1S4J!sy,!tu&IQ4J!tu3JQ!sb$!tu%!$,P'!tu9!v;%fT!tu-SfT!tu2!t,$DfY!tn&W!tn%K!$=4%49O1Q4KO2S4L!$='-XQ4KQ4L!$='-WO1fW!uM,B!#H-$Q49O!$='3WO!$=':49!s?2!$='&W!$<[&49fTO2!s$1!$Nz%E!#[}$E!#Yv%!vi-1EQ4=O1S4M!sL&!y<0KfY!ul%NQ4M!w73MQ4N!w7+4=!sT'!w78!tM%!tz&!w7%V!v2$!w74!ta%>O1S4O!sY,!ta/Z!ta%PQ4O!ta3OQ4P!ta,>!sT'!ta8!w1$E!v,$!ta'WfX!ta0!xp&]!tG&[!tG%Q!xp'?O1Q4QO2S4R!xp/\Q4QQ4R!xp/[O1f[!xp/[fZO2Q4?!xp5[!xp=?!xp:[!xp+?fX!xp;Q2d!ug%Y!vo4]!uN%S!sL$hO1S4T!vw3TQ4S!|k,h!s\'!vw8Z!t6%[!vw-Z!ut$!vw2!tM'^!tM%U!tM$lO1S4V!tM3VQ4U!tM,l!s\'!tM8!v_$Ef\!tM-[f\!tM-!xD&a!tM&_!tM%W!xD&2qO1Q4WO2S4X!xD/`Q4WQ4X!xD/_O1f_!xD/_f^O2Q2q!xD5_!xD9!$3A$!x<1_!x<'2qf\!x<<1Kf`O1!~3%2u!xA+!u~,Q2x!~Q+a!~Q&!v^&x!s:'!v^8^!v^%_!v^-^!u]$!v^0!t7/{!t7+b!t71{!s:'!t78!v2$E!u=$!t7'_f`!sR-!wm$e!t%&c!wm%YQ!$M3'cfbO2S4ZO1Q4YO2S4[!wv/dQ4YQ4[!wv/cO1fc!wv/!sh$Q4Z!wv5c!}<=Z!}<:c!}<+Zf`!w~7!vQ-1MfdfcO2S4\!vZ+d!vZ04\!s:'!vZ8b!vZ%c!vZ-b!uR$!sR%g00hAS4]!sW$FQ1GfcfdO2S4!xK$8Q1DfiQ1EfeO1f0O3i2\1zpB012\f\Q2XQ4^!so$S4_g00h]S4`Q4^O1O6Q1DfhQ1EfdO1Q4_O3Q!t3/dfeO2S4a!t3&!wN$!t6$f!t6$4!t10a!t1&bQ4`Q4a!t+%!sY$h!ti&Q4bO4g00jZS4cQ1Dfj!vI&h!xz%!$[,,hfgO2S4!s[$!u_$!$[,/iQ4dQ4fO4S4g!x},hO1fhO2S4h!y$,!sn$Q4!u=$i!xf,39!#wH$4j!xz1!$[,,S4!$;3-!tr%2S4l!y$$e!v7%mO2S4nO2S4oO2S4pO2S4qO2S4rO2g00k5!uX$ffO1!xB&eff!xB&S4s!u;%!$S10!s%$nQ1oQ1p!$0]51z!$/c$}O!$/Y,!#MX85!$-d-!#MF33!#MV3!#MF&S4t!#MIC!#Iv=g00l`S4uQ18Q4DQ2HO3Q3hQ4E!#X,2!#JzV2CQ2DQ4D!srKK!#KA+o!sH<!t?@>!s+$EQ!uG%2CQ2E!wH$2D!sB'HQ!#O4-7!#kan!#3#&f4f0O2f!xh$9f3f5O2Q19f2f!#7c%2P!{T&4Q1Gf5f4!#=%$Bf3f6!#4]$!#kMRf0!zv1f!|U$!zv%v!}Y&i!|{%wO1S4x!~#&i!~#%yQ1EfgO1f3f<f@O!#|u$7O7Q4cQ4gQ4rg00mC!#3Q'Q!{r+0!up'!{B%!{@33!#uK-S4z!zgD!xo,2K!w\IS4{!tR'9f0!$Rl+!vc/!vW+S4|f0Q!ue,@O!#~^$7!u=:!u$F!zL@E!$4]/!#U4IJ!|B$!z~%H!z~%!#U?+!v/E!v+,1f!#~F%1:Q1G!v2%!v47!v1%4xf8!v,3!s%+!#58'|!#4z:!#44`Q!#4/+C!#4/oE!#4/9!#3KEH!wK'EQ2H!#3K1C!#3K/!#3Gv2!#3G+2!#3G%Q1Bf2Q1G!$[?$!#38$4f5!#365!#30G!~w$fgO1Q4xQ4yf3f<O!#Z2$7O9!~X$hQ4qQ4{Q4|f0fi!#36%fZ!y<+4cQ4iQ4p!u7-!~f=3e!#`jE!w]H2E!wR&!$aW&S4}!xH+4}!wSO!u0-!v}$0f1!$9$$!s6&1!wN&2!vy;f0Q4wfhfifVO4!v5-jQ4oQ1!#>Z33aQ1z!#>O=2Q18f1O2!vGC3v!#`3/!ugAS4~!ys+f0!#G_%!s3$1!#i;,!uR%S50f0Q3<fRO2!uE-kQ4nQ4~Q!sD$1=Q4wQ1C!$pR$!sL-lQ4mg00o@S51fe!$M3%9Q1:fe!#47+@O2S5!s4+=!$T0%!{%1Q51!t1'!sO&4w!sh,CO2S53!sh+Q1MfkfjO!$wQ$!so4!$T7%!tW&hO2Q!tL+3G!tE51Kfk!#KB'!#Dz&kO1O2Q!tB0KfmO1!t@6g0101S54Q1GfifjO2S55Q2S!st+5!~&'!$c7%56!s4'XQ1Gfkfl!#Jc&!ti24Q1GQ1Mfm!sH$!tN%O2S57!t+07O2Q!sy1Q1Mfofn!sZ%o!sZ%!$Hh%59!t322R!sW&nfm!sW%n!#Lo'!$$w+58!#qT+59O2Q1=Q!sy&O!$$o/!s;&!$$o3!t1$pfo!t1%p!tb%!v-';O2Q1OQ5;!u|0Q2]Q!sI&!$${3!su$qfp!su%q!su%<!su&=!v:%5=!$%/3!sI&!$%/0!sr$rfq!sr%r!sr%!$$J&!$%;/!s<'!$%;/!se$sfr!se%s!se%!$$r%5?!se'g010bS5@g011>S5AQ!sI&S5BeQ5B!wM%fq!sm$!wA11GfrfsO2S5C!$,C/5C!vL&!wR$C!wR7C!wR:fsftO2S5D!tQ&E!wF&E!wF5D!wF:ftfuO2S5F!si&!$\t%5G!w:5F!w:7fufvO2S5H!w-8H!w-7fvfwO2S5I!vz&I!sY+5@Q5AQ!s?&S5JeQ5J!$Bn%z!~7'!$eF-{O!$eF3{!~8+!~I&!s7,!vq/!s?-!$e@5|!sA&S5K!vp&K!#35/!$Bn%!sM'!$e:5}!sh+L!vo&LQ!$Bn5!sM'!$e42~!#Y9-!vn,!s@/!$e-0p+01!%<?+!s5'!vw2!sM1S5MeQ5MQ2Rf~!#6e$!$`n&!sL$!$`q-!s7&!$`t&!s5/!vs-!s=,!$`t1p+01A!#94%N!vo&N!#91/Q2]!sK,!$`t1p+01B!sd&O!vk&O!vk3!sK,!$`t-p+01!$en$!vg1!s>-!$`t,p+01D!s<$!s0$!v[1!sC,S5PeQ5P!$qv$p+01Gp+01FO2!z^3!sC$H!sH$O2S5Q!zi05Q!ze-!s3+!~T0Q!z]9!s}$I!t&$O2S5!%GC$S5S!vw&S!zh4!sI&!zd4!so$J!st$O2S5!%Ee$S5!$d{%5U!~`5T!zk6!sl$!yo$JO2S5V!zv7!s<'!$qJ0p+01L!sd$O2S5!%ET%5W!~l3!s?%S5XeQ5XQ2R!t9$!zo5K!zo3K!zo1K!zo9K!zo;L!x[&!$,c%5Y!zo7L!zo;M!sd&Z!vk&Z!zo7M!zo8N!zo:N!zo8O!zo+O!zo5!sC%S5[eQ5!$hr$!s%JnQ1o!$g_+!$gF+!$h\-!s%-3bO1S5\O1O1S5]O1S5!#nV$5_O2S5`O3!so95]!#er$z!$h4'!$j4$12m!s-%3V!t>$!yg$z!sl+!tT+5!#l]%!s<$5`!sE05^O2!s1'\O2!$i@$!#I4%O!#`_C!s+%2Q18f8O2f4!s80<O2f>!$=6-f2!sF0:O2f6!s80>!sX3!$>C4!sN$9O2!$0++!s8$=!t:43!s^6;!sL1f7!$>|g!$0ee12Q4BO!$>i$!$0WO!s=:!$@_J!$Q`=2@Q44!ta'5!tae!vDK!$g;5!vD/!ta'!$lWf!$C}KH!vD@@!vD'A!taO!#[pD!t0%3sO2S5a!$WK&P!t9$3m!#_Y6!u\:6!tZaA!$CQ8!#X,\5aQ2EO3S5bQ2DQ43!t$hHQ2DQ5a!srg41!srm!uh&bQ41!#Zo%B!s}m3k!s}+!t|L!$:Y,!}_;u!tiaJ!%?J/!sr+3p!$;o&!s$9!#b<Xi2]4__x!s4%]i2^4__x7!s4$^i2_4__x8!s4$_i2`4__x9!s4$`i2a5__x10!s5$ai2b!s5$!%?Y$bi2c!s5$!tK%ci2d!s5$!tT%di2e!s5$!t]%eQ!#>\;!s%4!$qu'7!$qu+>O2S5cf4!#BP,!$]I'9!$]I+!sM$df;!sM-!st15cf5!sj74!sC$df<!sC-1OQ1Gf9Q1P!%l+&!sQ$>!#y[$5eQ5eQ19Q1Bf<f8O2!%dn$9f8!%fK$9!t^&!sI%Q1Bf?!%k>$CO2f!#\u&Bf?!s7-!t,$?!t,&fQ5f!#Dq$f?O2S5gQ5g!tg%!s+z!#gQ=!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$ef0!#EZ%Q!#EB$!#IV'Tp+01SO2S5!%UV%!sM%R!sM,K!sM$!#Q8'=Q!sP'!#QU'!sC+5h!t1$!s~+R!#FI%!tC&!s3%R!#FV'S!sf,f6f<fBfHftfxf|p+01Ap+01Ep!#KI&Lp+0!u$%Np+01Op+01PO!$Cv$7!#IU&!sP$SO1O2ei2f3H3!#f{$fi2g3H3!#j?$gi2h3H3!#dP$hi2i3H3!}o%ii2j3H3!~&%ji2k3H!$FG%ki2l3H2!#w$$li2m3H!$Fg%mi2n3H2!$ty$ni2o3H2!$tz$oi2p3H2!tP%!%JT$!$G0@!$F|@!$Fp@!$Fd@!$FX;i2q7__sat6!u&%qi2r!s7&!uH%ri2s!s7&!uf%si2t!s7&!v+%ti2u!s7&!vJ%ui2v!s7%7!vh%v!#nk'fQ4wfDO!#ng%!#F@$!s$'i2w2W!u1%wi2x2R!s2%xi2y2S!#6?$yi2z2S!#4r$z!#vF$n200100001012!s/$0!#5v$[i2{2S!#5U${!sR+1!sR;|2S!#68$|!sRE}2S!#6s$}!sR?!v}%~2Q!s~%~i302Q!s^$30!u2?!s^$312P6!sR$1i322P!uv$32!ujD332P!v>$33!sRE42P!v>$34!ujD352P!u>$35!sRE62P!u^%6!v>C!sX$w!s+$xi373A6!u3%7i382R!s2%8i392R!tw%9i3:2R!tW%:i3;2R!t7%;i3<2Hn!s2$<i3=3RHI!s3$=i3>3RLO!s3$>i3?1!sK%?i3@1A!s1$@i3A1m!s1$Ai3B3RNG!s3$Bo").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

Section AllocCalls.
Variable AI : AMallocIface.

(* [comment removed for export] *)
Definition aunw5 (m : amem) (L : alayout) (PC : Z) (sp s0 ra : word) (tr : list Z) : Prop :=
     (bv_unsigned sp + 16 < al_top L
      /\ uchain m (al_top L) PC (bv_unsigned sp) (bv_unsigned s0) UDEPTH tr /\ (length tr <= 28)%nat
      /\ In (PC :: bv_unsigned ra :: tr) (al_U L))
  \/ (al_top L <= bv_unsigned sp + 16 /\ bv_unsigned sp < al_top L /\ In [PC] (al_U L)).

Lemma aunw_of5 : forall L RNG0 st LB m RNG lo PC (sp s0 ra : word) tr,
  AHEAP AI L RNG0 st LB m ->
  aunw5 m L PC sp s0 ra tr -> rng RNG lo (al_top L - lo) -> aunw m L RNG lo PC sp s0 ra tr.
Proof.
  intros L RNG0 st LB m RNG lo PC sp s0 ra tr AH H5 HR. pose proof (AI_layout AI _ _ _ _ _ AH) as (_ & _ & TOP47 & _).
  destruct H5 as [(A & B & C & E)|(A & B & C)]; [left| right].
  - split; [exact A|]. split; [exact B|]. split; [exact C|]. split; [exact E| exact HR].
  - split; [exact A|]. split; [lia| exact C].
Qed.

Lemma rng_below_sp : forall RNG lo L (sp : word) m, rng RNG lo (al_top L - lo) -> stk bsegs m lo (bv_unsigned sp) -> bv_unsigned sp <= al_top L ->
  rng RNG lo (bv_unsigned sp - lo).
Proof. intros RNG lo L sp m HR [_ _] TOP. eapply rng_sub'; [exact HR| lia]. Qed.

(* [comment removed for export] *)
Lemma implMA_afree_call : forall (L : alayout) (RNG : footprint)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (s : APS) (LB : list ablock) (p : AsanCtrl.aptr) (A n lo : Z) (tr : list Z),
  AHEAP AI L RNG (aps_m s) LB m -> In (HB p A n) LB ->
  mem_inv bsegs m ->
  stk bsegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - AFREE_STACK ->
  tp = Z_to_bv 64 ATP ->
  a0 = Z_to_bv 64 A ->
  aunw5 m L AFREE_PC sp s0 ra tr ->
  bv_unsigned s0 <> bv_unsigned sp + 8 -> 4096 <= bv_unsigned ra -> bv_unsigned ra <> AFREE_PC ->
  bv_unsigned sp mod 16 = 0 ->
  rng RNG lo (al_top L - lo) ->
  aps_ok L s ->                                               (* [comment removed for export] *)
  implMA RNG (afree_M p) s
    (fun _ s' RNG' ms' => aps_rest s' = aps_rest s
       /\ afree_post (aci AI) (AHEAP AI) L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (aps_m s) LB p lo m (aps_m s') RNG' ms')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AFREE_SYM) fc None m (seg_rom bsegs)).
Proof.
  intros until tr. intros AH HIN MI ST BOT LOS TP A0 U5 NS8 RA4 RAPC SP16 RSTK [ROK AT].
  assert (TOPS : bv_unsigned sp < al_top L) by (destruct U5 as [(A5 & _)|(_ & A5 & _)]; lia).
  pose proof (aunw_of5 _ _ _ _ _ _ _ _ _ _ _ _ AH U5 RSTK) as UW.
  assert (RLO : rng RNG lo (bv_unsigned sp - lo)) by (eapply rng_sub'; [exact RSTK| destruct ST as [? _]; lia]).
  apply implMA_afree; [exact AT|]. eapply implF_epost_mono; [eapply (AI_free AI); eauto|].
  cbv beta. intros st' RNG' ms' PO. split; [reflexivity| exact PO].
Qed.

(* [comment removed for export] *)
Lemma implMA_afree_null : forall (L : alayout) (RNG : footprint)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (st : astate) (LB : list ablock) (lo : Z) (tr : list Z),
  AHEAP AI L RNG st LB m ->
  mem_inv bsegs m ->
  stk bsegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - AFREE_STACK ->
  tp = Z_to_bv 64 ATP ->
  a0 = Z_to_bv 64 0 ->
  aunw5 m L AFREE_PC sp s0 ra tr ->
  bv_unsigned s0 <> bv_unsigned sp + 8 -> 4096 <= bv_unsigned ra -> bv_unsigned ra <> AFREE_PC ->
  bv_unsigned sp mod 16 = 0 ->
  rng RNG lo (al_top L - lo) ->
  evtF bsegs RNG (afree_null_post (aci AI) (AHEAP AI) L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st LB lo m)
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AFREE_SYM) fc None m (seg_rom bsegs)).
Proof.
  intros until tr. intros AH MI ST BOT LOS TP A0 U5 NS8 RA4 RAPC SP16 RSTK.
  pose proof (aunw_of5 _ _ _ _ _ _ _ _ _ _ _ _ AH U5 RSTK) as UW.
  assert (RLO : rng RNG lo (bv_unsigned sp - lo)) by (eapply rng_sub'; [exact RSTK| destruct ST as [? _]; destruct U5 as [(A5 & _)|(_ & A5 & _)]; lia]).
  eapply (AI_free_null AI); eauto.
Qed.

(* [comment removed for export] *)
Lemma implMA_amalloc_call : forall (L : alayout) (RNG : footprint)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (s : APS) (LB : list ablock) (n lo : Z) (tr : list Z),
  AHEAP AI L RNG (aps_m s) LB m ->
  mem_inv bsegs m ->
  stk bsegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - AMALLOC_STACK ->
  tp = Z_to_bv 64 ATP ->
  a0 = Z_to_bv 64 n -> 1 <= n <= AREQMAX ->
  aunw5 m L AMALLOC_PC sp s0 ra tr ->
  bv_unsigned s0 <> bv_unsigned sp + 8 -> 4096 <= bv_unsigned ra -> bv_unsigned ra <> AMALLOC_PC ->
  bv_unsigned sp mod 16 = 0 ->
  rng RNG lo (al_top L - lo) ->
  aps_ok L s ->                                  (* [comment removed for export] *)
  implMA RNG (amalloc_M n) s
    (fun r s' RNG' ms' => aps_rest s' = aps_rest s
       /\ amalloc_post (aci AI) (AHEAP AI) L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (aps_m s) LB n lo m (aps_m s', r) RNG' ms')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AMALLOC_SYM) fc None m (seg_rom bsegs)).
Proof.
  intros until tr. intros AH MI ST BOT LOS TP A0 HN U5 NS8 RA4 RAPC SP16 RSTK [ROK AT].
  pose proof (aunw_of5 _ _ _ _ _ _ _ _ _ _ _ _ AH U5 RSTK) as UW.
  assert (RLO : rng RNG lo (bv_unsigned sp - lo)) by (eapply rng_sub'; [exact RSTK| destruct ST as [? _]; destruct U5 as [(A5 & _)|(_ & A5 & _)]; lia]).
  apply implMA_amalloc; [exact AT|]. eapply implF_epost_mono; [eapply (AI_malloc AI); eauto|].
  cbv beta. intros [st' r] RNG' ms' PO. split; [reflexivity| exact PO].
Qed.

(* [comment removed for export] *)
Lemma uchain_data : forall m top pc sp fp k, fp <= sp -> uchain m top pc sp fp k [].
Proof. intros. apply uc_stop. lia. Qed.

(* [comment removed for export] *)
Lemma aunw_chain : forall m L PC (sp s0 ra : word) tr,
  bv_unsigned sp + 16 < al_top L -> uchain m (al_top L) PC (bv_unsigned sp) (bv_unsigned s0) UDEPTH tr -> (length tr <= 28)%nat ->
  In (PC :: bv_unsigned ra :: tr) (al_U L) -> aunw5 m L PC sp s0 ra tr.
Proof. intros. left. auto. Qed.
Lemma aunw_data : forall m L PC (sp s0 ra : word),
  bv_unsigned sp + 16 < al_top L -> bv_unsigned s0 <= bv_unsigned sp -> In [PC; bv_unsigned ra] (al_U L) -> aunw5 m L PC sp s0 ra [].
Proof. intros. left. split; [assumption|]. split; [apply uchain_data; assumption|]. split; [cbn; lia| assumption]. Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma aheap_pres_of_munch : forall CI LB SP W m m',
  munch W m m' -> wmono bsegs m m' ->
  (forall a, aclient_addr CI LB SP a -> outside W a) ->
  aheap_pres CI LB SP m m'.
Proof.
  intros CI LB SP W m m' MU WM HO a Ha Hc. split; [apply MU; rewrite wa_unsigned by lia; apply HO; exact Hc| intros Hw; apply WM; exact Hw].
Qed.

(* [comment removed for export] *)
Lemma aheap_pres_stack_writes : forall (CI : list (Z * Z)) L RNG st LB m0 W m m' SP lo,
  AHEAP AI L RNG st LB m0 ->
  (forall b, In b LB -> AIMG_HI <= ab_addr b /\ 0 <= ab_size b /\ ab_addr b + ab_size b <= ATOP) ->
  (forall iv, In iv CI -> snd iv <= AIMG_HI) ->
  munch W m m' -> wmono bsegs m m' ->
  Forall (fun iv => lo <= fst iv /\ snd iv <= SP) W -> ATOP <= lo ->
  aheap_pres CI LB SP m m'.
Proof.
  intros CI L RNG st LB m0 W m m' SP lo AH BB CIB MU WM FW CL.
  assert (OUT : forall a, a < lo \/ SP <= a -> outside W a).
  { clear MU WM. intros a HA. induction W as [|[wlo whi] W IH]; [exact I|]. cbn. inversion FW as [|x l [F1 F2] FW']; subst. cbn in F1, F2.
    split; [lia| apply IH; exact FW']. }
  eapply aheap_pres_of_munch; [exact MU| exact WM|].
  intros a Hc. apply OUT. unfold AIMG_HI in *.
  assert (HA : a < lo \/ SP <= a).
  { destruct Hc as [H|[(iv & Hiv & Hr)|[(b & Hb & Hr)|(a' & Ha' & ->)]]].
    - right; lia.
    - left. pose proof (CIB iv Hiv). lia.
    - left. pose proof (BB b Hb). lia.
    - left. rewrite shad_div. unfold ASHOFF.
      assert (A47 : a' < 2^47) by (destruct Ha' as [H|[(iv & Hiv & Hr)|(c & FA & fn & Hb & Hr)]]; [lia| pose proof (CIB iv Hiv); lia| pose proof (BB _ Hb); cbn in *; lia]).
      clear - A47 CL. Z.div_mod_to_equations. lia. }
  exact HA.
Qed.

End AllocCalls.

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma hb_ids_app : forall L1 L2, hb_ids (L1 ++ L2) = hb_ids L1 ++ hb_ids L2.
Proof. intros. unfold hb_ids. rewrite flat_map_app. reflexivity. Qed.

Lemma lb_remove_notin : forall p LB, ~ In p (hb_ids LB) -> lb_remove p LB = LB.
Proof.
  intros p LB. induction LB as [|b LB IH]; intros NI; [reflexivity|].
  unfold lb_remove in *. rewrite filter_cons. unfold hb_ids in NI. cbn [flat_map] in NI. rewrite in_app_iff in NI.
  destruct (decide _) as [Y|N].
  - f_equal. apply IH. intros H; apply NI; right; exact H.
  - exfalso. apply N. destruct b as [[q|c] bA bn]; cbn [ab_kind abkind_eqb negb] in *; [| exact I].
    destruct (N.eqb_spec q p); [| exact I]. exfalso. apply NI. left. left. exact e.
Qed.

Lemma lb_remove_headA : forall p A n LB, List.NoDup (hb_ids (HB p A n :: LB)) -> lb_remove p (HB p A n :: LB) = LB.
Proof.
  intros p A n LB ND. unfold hb_ids in ND. cbn [flat_map ab_kind app] in ND. apply NoDup_cons_iff in ND. destruct ND as [NI _].
  unfold lb_remove. rewrite filter_cons. destruct (decide _) as [Y|N].
  - exfalso. revert Y. cbn [ab_kind abkind_eqb]. rewrite N.eqb_refl. cbn. intros Y; exact Y.
  - apply lb_remove_notin. exact NI.
Qed.

Lemma lb_remove_secondA : forall p A n b0 LB, List.NoDup (hb_ids (b0 :: HB p A n :: LB)) -> lb_remove p (b0 :: HB p A n :: LB) = b0 :: LB.
Proof.
  intros p A n b0 LB ND.
  assert (ND' : List.NoDup (hb_ids (HB p A n :: LB)) /\ ~ (exists q, ab_kind b0 = ABHeap q /\ q = p)).
  { unfold hb_ids in *. cbn [flat_map] in ND |- *. destruct b0 as [[q|c] bA bn]; cbn [ab_kind app] in *.
    - apply NoDup_cons_iff in ND. destruct ND as [NI ND]. split; [exact ND|]. intros (q' & E & ->). inversion E; subst. apply NI. left. reflexivity.
    - split; [exact ND|]. intros (q' & E & _). discriminate. }
  destruct ND' as [ND1 NB0].
  unfold lb_remove. rewrite filter_cons. destruct (decide _) as [Y|N].
  - f_equal. apply lb_remove_headA. exact ND1.
  - exfalso. apply N. destruct b0 as [[q|c] bA bn]; cbn [ab_kind abkind_eqb negb] in *; [| exact I].
    destruct (N.eqb_spec q p); [| exact I]. exfalso. apply NB0. exists q. auto.
Qed.

Lemma NoDup_hb_ids_perm : forall L1 L2, Permutation L1 L2 -> List.NoDup (hb_ids L1) -> List.NoDup (hb_ids L2).
Proof.
  intros L1 L2 P ND. eapply Permutation_NoDup; [| exact ND]. unfold hb_ids. apply Permutation_flat_map. exact P.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma unpoisoned8_rd : forall m P, unpoisoned m P (P + 8) -> P mod 8 = 0 ->
  ov_read_bytes bsegs m (wa (Z.shiftr P 3 + ASHOFF)) 1 = Some [Z_to_bv 8 0].
Proof.
  intros m P U P8. pose proof U as (A & B & _).
  rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. rewrite Z.add_comm.
  apply ov_read1_of_byte; [unfold ASHOFF; Z.div_mod_to_equations; lia| unfold ASHOFF; Z.div_mod_to_equations; lia|].
  apply (unpoisoned_full m P (P + 8) (P / 8) U); Z.div_mod_to_equations; lia.
Qed.

(* [comment removed for export] *)
Lemma unpoisoned8_rd_off : forall m lo hi P k, unpoisoned m lo hi -> lo <= P + k -> P + k + 8 <= hi -> (P + k) mod 8 = 0 ->
  ov_read_bytes bsegs m (wa (Z.shiftr (P + k) 3 + ASHOFF)) 1 = Some [Z_to_bv 8 0].
Proof.
  intros m lo hi P k U H1 H2 H8. apply unpoisoned8_rd; [| exact H8]. eapply unpoisoned_sub; [exact U| lia| lia].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma shad_lt_KHIGH : forall a, 0 <= a -> a < KEND -> Z.shiftr a 3 + ASHOFF + 1 <= KHIGH.
Proof. intros a A0 AK. rewrite Z.shiftr_div_pow2 by lia. unfold ASHOFF, KHIGH, KEND in *. Z.div_mod_to_equations. lia. Qed.

Lemma c1_of_byte : forall m s b, 0 <= s -> s + 1 <= 2^64 -> m (wa s) = Some b -> rw_cells bsegs m s [C1 b].
Proof. intros. apply rw_cells_C1_of_byte; assumption. Qed.

Lemma unpoisoned8_c1 : forall m P, unpoisoned m P (P + 8) -> P mod 8 = 0 -> P + 8 <= KEND ->
  rw_cells bsegs m (Z.shiftr P 3 + ASHOFF) [C1 (Z_to_bv 8 0)] /\ Z.shiftr P 3 + ASHOFF + 1 <= KHIGH.
Proof.
  intros m P U P8 PK. pose proof U as (A & B & _). split; [| apply shad_lt_KHIGH; unfold KEND in *; lia].
  rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8.
  apply c1_of_byte; [unfold ASHOFF; Z.div_mod_to_equations; lia| unfold ASHOFF; Z.div_mod_to_equations; lia|].
  rewrite Z.add_comm. apply (unpoisoned_full m P (P + 8) (P / 8) U); Z.div_mod_to_equations; lia.
Qed.

Lemma unpoisoned8_c1_off : forall m lo hi P k, unpoisoned m lo hi -> lo <= P + k -> P + k + 8 <= hi -> (P + k) mod 8 = 0 -> hi <= KEND ->
  rw_cells bsegs m (Z.shiftr (P + k) 3 + ASHOFF) [C1 (Z_to_bv 8 0)] /\ Z.shiftr (P + k) 3 + ASHOFF + 1 <= KHIGH.
Proof.
  intros m lo hi P k U H1 H2 H8 HK. apply unpoisoned8_c1; [| exact H8| lia]. eapply unpoisoned_sub; [exact U| lia| lia].
Qed.

(* [comment removed for export] *)
Lemma node_shadow_c1 : forall m U k, ablock_shadow m U 24 -> U mod 8 = 0 -> 0 <= U -> U + 24 <= KEND ->
  (k = 0 \/ k = 8 \/ k = 16) ->
  rw_cells bsegs m (Z.shiftr (U + k) 3 + ASHOFF) [C1 (Z_to_bv 8 0)] /\ Z.shiftr (U + k) 3 + ASHOFF + 1 <= KHIGH.
Proof.
  intros m U k SH U8 U0 UK Hk. split; [| apply shad_lt_KHIGH; unfold KEND in *; lia].
  assert (E : Z.shiftr (U + k) 3 + ASHOFF = shad U + k / 8).
  { rewrite shad_div, Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations. lia. }
  rewrite E. apply c1_of_byte; [rewrite shad_div; unfold ASHOFF; Z.div_mod_to_equations; lia| rewrite shad_div; unfold ASHOFF, KEND in *; Z.div_mod_to_equations; lia|].
  rewrite (SH (k / 8)) by (Z.div_mod_to_equations; lia).
  f_equal. f_equal. destruct Hk as [->|[->| ->]]; reflexivity.
Qed.
Lemma node_shadow_c1_0 : forall m U, ablock_shadow m U 24 -> U mod 8 = 0 -> 0 <= U -> U + 24 <= KEND ->
  rw_cells bsegs m (Z.shiftr U 3 + ASHOFF) [C1 (Z_to_bv 8 0)] /\ Z.shiftr U 3 + ASHOFF + 1 <= KHIGH.
Proof. intros m U SH U8 U0 UK. destruct (node_shadow_c1 m U 0 SH U8 U0 UK ltac:(left; reflexivity)) as [A B]. rewrite Z.add_0_r in A, B. split; assumption. Qed.

(* [comment removed for export] *)
Lemma c1_rd : forall m s b, rw_cells bsegs m s [C1 b] -> ov_read_bytes bsegs m (wa s) 1 = Some [b].
Proof. intros m s b H. pose proof (rw_cells_read bsegs m s [C1 b] 0 (C1 b) H eq_refl) as RD. rewrite Z.add_0_r in RD. exact RD. Qed.
End CANSEC1.
