(*         P2-B: lifted to J6U/Infl6's statement layer on P's frame (                  ). *)
(*         TRIAL            (ZI_INFLATE_P converter route): J6S/Infl6 carried to the dsl plain image by        's pipeline
   (tablify value mode against                      +                         ). Scratch only. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrEP.v md5                                  *)
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Inftrees.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvKit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateGarb.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvLoop.
From Stdlib Require Import NArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From LinuxProcessSemantics.LinuxProcessSem Require Import State.
From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From LinuxProcessSemantics.Riscv Require Import Instr.
From LinuxProcessSemantics.Riscv Require Import Decode.
From LinuxProcessSemantics.Riscv Require Import DecodeC.
From LinuxProcessSemantics.Riscv Require Import Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import CatExec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import CatSim.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import SeqExec.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import StoreOk.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Tac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvApi.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvCall.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import HarnessKit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflCtx6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6U Require Import InflWb0.   (* P2-B: win0_stmt / WCL (image-free,       ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvW.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflArmLib6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflArmLib6bp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflNeed6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflArmLib6cp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflArmLib6dp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflDisp6p.   (* P2-B: DISP_STMT / disp_run live there *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import UpdWin6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateRc.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateCall.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZChecksum.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import InflLoop6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import Callee6ip.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_Infl6p () := KReplay.lz_vm "#$XfC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option!sH/!uH4Z00C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b3J6P9InflCtx6p8iframe6p!t^25Logic2eq00C8!t8U8PropExec4getrK!v,D!wB>1Z!w;/!tk-4True01C!t'@4BvWfC9!u8U2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3sub!wTj5cv_sp!ssj9INF_FRAME!swj6ic_ret!x~W5Hoare6ret_ok!vKnR!{nk5ic_s!{k93and00!xm<2le!y1=add!x<lMG6P_TOP!swj;INF_SCRATCH!uS>t!uS=po!{{=6modulo!~5@1!x&nZP!yln!ssl4ic_S!srkcv!srl5ic_I0!vPn!sspNI!u]nP!tho!sspNO!u]nWB!thn!ssqN!#?A8or!#@Smc_flush!svkcv!svp7ic_TOT!uek7cv!suo8ic_hooks!xcnfa!ssof!ssj6cv_opq!stj9ic_nofastI!#Eu<!wkk6ic_o_Z!stkoffimg!tjpS!stpI!stpP!stpW!~und_fZ!#KeY6SymAux3sep!t_qS!suqI!suqP!suq!x;qZ!vZqZ!vZqZO!suq!vZqS!ucqS!y?qS!ucqI!tlqI!tlqP!suosp47!suj9ic_SbelowC=!sw^6Infl6p!s,%A3FXG4Call>!#^J&_slots!#7=ZMemRel4cell!um\2DP5DPImg5psegsK!#ac:3nat!#^]3!sE2!#^`A;bv_unsigned!#a;9x00I!#[;U6CatSim6msteps!#b#bmkst!u@A7Z_to_bv!z'j8pc6p_ret!sv]D6P6Segs6p7s6p_romC4!#Y#%5Lists4List2In!x0<4lis!xP?!sF%1!vy`9u64_rangeC!xn78eq_ind_r!#dud6zw_mod!uD,!u|%7ListDef6Forall02I!#AH\Ex28sidecond00C!sobc_denot!smZ9!sm%Tac3mkEC!}\<app!t0d6NoVals!snd2F0!udeF0'K!x1j5K!z4d4expr02!t`k6!#8g`<cell_read_at!~m+9micromega9SatDivModCZ_mod_nonneg!s,&!#eG;>pow_pos!sNC:pow!sJ&I!tK5:ZM!s1';!s_%!uV$!#t]=!#4/$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PE!zS%!stC3Op2!#uu-!u'81!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#vs72eq01!va=bool00K!sFA1!tZA=!tZ0C!yQ<4find!#n\<mul!#n\<of_na!#oA<9mod_small!tM6;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!#=G8!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#F$?!~hG8!sJF5!}/E1!}/I3!sMI!t?F7!{{<!$'w&2!#CK_3rdn!$$veed!tvD1!$0e:?!s<26BvBase=bytes_le_to_Z!#?Cc9symex_re!}u=4la!#4m-!#yq53!#EYB1!#Dh`9scs!#Dii=!t`%_of_rev!#7;73and!u$\!t8,7pins_ok!#8,<prod00I!#Bpi!#8v=!t7$!#<-E3!~lF3!smE4!#PA_<InflArmLib6p8mod64_lo!sythi!~>fvv!y=d8vb_go!#K2f8f!spk7rg!sp$!#PG`6region00K!smh1!#A>A2!#3j`7flat_ok!#Pf<snd!t1a6sok!t0@fs!#57d8!x&&!xte;!#8i$!#F<$!uo`3cfg01!yda5aview00!#c1v7epi_rds!u\a9sym_state01!#Smj3!sok!wDb6sentry!#:L[!vA5!#\;a3run!{He!uK$!t_%!}L<6length!#3daregs_ok!#3Gb_reg!~8e6reg_i!v^e7changed!soesr_pins!v=a5sr_i!#7Jbinv!wnd4s_pc!sia9mem!#Fq_!v2+_log!#R776!#hX$C!#3hdzw_u!#X-9x!#X--!$Ub50!#nC@5bv_eq!#jg;tra!yKc6sr_getC3!tU%7tactics<f_equal_hel!$KO85False00".

Module InflLv.
(* [comment removed for export] *)
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.Prog.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.ZIface.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.InflateState.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.Inftrees.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.InflateFast.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.InflateArms.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.Inflate.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.InflateInv.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.InflateInvKit.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.InflateGarbBase.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.InflateGarb.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.InflateInvLoop.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.
(* [comment removed for export] *)

(* [comment removed for export] *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.
Definition pk5 (w : iw) : Z * Z * Z * Z * Z :=
  (is_check (w_s w), is_wrap (w_s w), is_flags (w_s w), ir_out (w_r w), ir_left (w_r w)).
Definition ol (w : iw) : Z * Z := (ir_out (w_r w), ir_left (w_r w)).
Definition eqo (w : iw) : Prop := ir_out (w_r w) = ir_left (w_r w).
Definition LVR (w w' : iw) : Prop := eqo w' \/ pk5 w' = pk5 w.

(* [comment removed for export] *)
Lemma LVR_trans : forall w1 w2 w3, LVR w1 w2 -> LVR w2 w3 -> LVR w1 w3.
Proof.
  intros w1 w2 w3 [A|A] [B|B]; try (left; exact B).
  - left. unfold eqo, pk5 in *. congruence.
  - right. congruence.
Qed.
Lemma eqo_of_ol : forall w w', ol w' = ol w -> eqo w -> eqo w'.
Proof. intros w w' E H. unfold ol, eqo in *. congruence. Qed.
Lemma LVR_eqo : forall w w', eqo w -> LVR w w' -> eqo w'.
Proof. intros w w' H [A|A]; [exact A|]. unfold eqo, pk5 in *. congruence. Qed.

(* [comment removed for export] *)
Definition KP {A} (m : AM A) : Prop :=      (* [comment removed for export] *)
  forall w, match m w with ARun _ w' => pk5 w' = pk5 w | ALeave w' => pk5 w' = pk5 w | ARet _ _ => True end.
Definition KO {A} (m : AM A) : Prop :=      (* [comment removed for export] *)
  forall w, match m w with ARun _ w' => ol w' = ol w | ALeave w' => ol w' = ol w | ARet _ _ => True end.
Definition GD {A} (m : AM A) : Prop :=      (* [comment removed for export] *)
  forall w, match m w with ARun _ w' => LVR w w' | ALeave w' => LVR w w' | ARet _ _ => True end.
Definition GE {A} (m : AM A) : Prop :=      (* [comment removed for export] *)
  forall w, match m w with ARun _ w' => eqo w' | ALeave w' => eqo w' | ARet _ _ => True end.
Definition NL {A} (m : AM A) : Prop := forall w w', m w <> ALeave w'.                 (* [comment removed for export] *)
Definition LV {A} (m : AM A) : Prop := forall w w', m w = ALeave w' -> LVR w w'.      (* [comment removed for export] *)
Definition LE {A} (m : AM A) : Prop := forall w w', eqo w -> m w = ALeave w' -> eqo w'.  (* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma KO_of_KP : forall {A} (m : AM A), KP m -> KO m.
Proof. intros A m H w. specialize (H w). unfold pk5, ol in *. destruct (m w); [congruence|congruence|exact I]. Qed.
Lemma GD_of_KP : forall {A} (m : AM A), KP m -> GD m.
Proof. intros A m H w. specialize (H w). destruct (m w); [right; exact H|right; exact H|exact I]. Qed.
Lemma GD_of_GE : forall {A} (m : AM A), GE m -> GD m.
Proof. intros A m H w. specialize (H w). destruct (m w); [left; exact H|left; exact H|exact I]. Qed.
Lemma LV_of_GD : forall {A} (m : AM A), GD m -> LV m.
Proof. intros A m H w w' E. specialize (H w). rewrite E in H. exact H. Qed.
Lemma LV_of_KP : forall {A} (m : AM A), KP m -> LV m.
Proof. intros A m H. apply LV_of_GD, GD_of_KP, H. Qed.
Lemma LV_of_NL : forall {A} (m : AM A), NL m -> LV m.
Proof. intros A m H w w' E. exfalso. exact (H w w' E). Qed.
Lemma LE_of_KO : forall {A} (m : AM A), KO m -> LE m.
Proof. intros A m H w w' He E. specialize (H w). rewrite E in H. exact (eqo_of_ol w w' H He). Qed.
Lemma LE_of_LV : forall {A} (m : AM A), LV m -> LE m.
Proof. intros A m H w w' He E. exact (LVR_eqo w w' He (H w w' E)). Qed.
Lemma LE_of_NL : forall {A} (m : AM A), NL m -> LE m.
Proof. intros A m H w w' He E. exfalso. exact (H w w' E). Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma KP_bind : forall {A B} (m : AM A) (f : A -> AM B), KP m -> (forall a, KP (f a)) -> KP (abind m f).
Proof.
  intros A B m f Hm Hf w. unfold abind. specialize (Hm w). destruct (m w) as [a w'|w'|rc w']; [| exact Hm | exact I].
  specialize (Hf a w'). destruct (f a w'); congruence.
Qed.
Lemma KO_bind : forall {A B} (m : AM A) (f : A -> AM B), KO m -> (forall a, KO (f a)) -> KO (abind m f).
Proof.
  intros A B m f Hm Hf w. unfold abind. specialize (Hm w). destruct (m w) as [a w'|w'|rc w']; [| exact Hm | exact I].
  specialize (Hf a w'). destruct (f a w'); congruence.
Qed.
Lemma GD_bind : forall {A B} (m : AM A) (f : A -> AM B), GD m -> (forall a, GD (f a)) -> GD (abind m f).
Proof.
  intros A B m f Hm Hf w. unfold abind. specialize (Hm w). destruct (m w) as [a w'|w'|rc w']; [| exact Hm | exact I].
  specialize (Hf a w'). destruct (f a w') as [b w''|w''|rc w'']; [| | exact I]; exact (LVR_trans _ _ _ Hm Hf).
Qed.
Lemma GE_bind1 : forall {A B} (m : AM A) (f : A -> AM B), GE m -> (forall a, KO (f a)) -> GE (abind m f).
Proof.
  intros A B m f Hm Hf w. unfold abind. specialize (Hm w). destruct (m w) as [a w'|w'|rc w']; [| exact Hm | exact I].
  specialize (Hf a w'). destruct (f a w') as [b w''|w''|rc w'']; [| | exact I]; exact (eqo_of_ol _ _ Hf Hm).
Qed.
Lemma GE_bind2 : forall {A B} (m : AM A) (f : A -> AM B), NL m -> (forall a, GE (f a)) -> GE (abind m f).
Proof.
  intros A B m f Hm Hf w. unfold abind. destruct (m w) as [a w'|w'|rc w'] eqn:E; [apply Hf | exact (False_ind _ (Hm w w' E)) | exact I].
Qed.
Lemma NL_bind : forall {A B} (m : AM A) (f : A -> AM B), NL m -> (forall a, NL (f a)) -> NL (abind m f).
Proof.
  intros A B m f Hm Hf w w'. unfold abind. destruct (m w) as [a w1|w1|rc w1] eqn:E; [apply Hf | intros X; exact (Hm w w1 E) | discriminate].
Qed.
(* [comment removed for export] *)
Lemma LV_bindG : forall {A B} (m : AM A) (f : A -> AM B), GD m -> (forall a, LV (f a)) -> LV (abind m f).
Proof.
  intros A B m f Hm Hf w w' E. unfold abind in E. specialize (Hm w). destruct (m w) as [a w1|w1|rc w1]; [| | discriminate].
  - exact (LVR_trans _ _ _ Hm (Hf a w1 w' E)).
  - injection E as <-. exact Hm.
Qed.
Lemma LV_bindN : forall {A B} (m : AM A) (f : A -> AM B), LV m -> (forall a, NL (f a)) -> LV (abind m f).
Proof.
  intros A B m f Hm Hf w w' E. unfold abind in E. destruct (m w) as [a w1|w1|rc w1] eqn:Em; [| | discriminate].
  - exfalso. exact (Hf a w1 w' E).
  - injection E as <-. exact (Hm w w1 Em).
Qed.
Lemma LE_bind : forall {A B} (m : AM A) (f : A -> AM B), KO m -> (forall a, LE (f a)) -> LE (abind m f).
Proof.
  intros A B m f Hm Hf w w' He E. unfold abind in E. specialize (Hm w). destruct (m w) as [a w1|w1|rc w1]; [| | discriminate].
  - exact (Hf a w1 w' (eqo_of_ol _ _ Hm He) E).
  - injection E as <-. exact (eqo_of_ol _ _ Hm He).
Qed.
Lemma KP_if : forall {A} (b : bool) (m1 m2 : AM A), KP m1 -> KP m2 -> KP (if b then m1 else m2).
Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.
Lemma KO_if : forall {A} (b : bool) (m1 m2 : AM A), KO m1 -> KO m2 -> KO (if b then m1 else m2).
Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.
Lemma GD_if : forall {A} (b : bool) (m1 m2 : AM A), GD m1 -> GD m2 -> GD (if b then m1 else m2).
Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.
Lemma GE_if : forall {A} (b : bool) (m1 m2 : AM A), GE m1 -> GE m2 -> GE (if b then m1 else m2).
Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.
Lemma NL_if : forall {A} (b : bool) (m1 m2 : AM A), NL m1 -> NL m2 -> NL (if b then m1 else m2).
Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.
Lemma LV_if : forall {A} (b : bool) (m1 m2 : AM A), LV m1 -> LV m2 -> LV (if b then m1 else m2).
Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.
Lemma LE_if : forall {A} (b : bool) (m1 m2 : AM A), LE m1 -> LE m2 -> LE (if b then m1 else m2).
Proof. intros A [|] m1 m2 H1 H2; assumption. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma KP_aret : forall {A} (a : A), KP (aret a). Proof. intros A a w; reflexivity. Qed.
Lemma KP_gs : forall {A} (f : inflate_state -> A), KP (gs f). Proof. intros A f w; reflexivity. Qed.
Lemma KP_gc : forall {A} (f : icall -> A), KP (gc f). Proof. intros A f w; reflexivity. Qed.
Lemma KP_gr : forall {A} (f : iregs -> A), KP (gr f). Proof. intros A f w; reflexivity. Qed.
Lemma KP_agets : forall {A} (f : iw -> A), KP (agets f). Proof. intros A f w; reflexivity. Qed.
Lemma KP_aget : KP aget. Proof. intros w; reflexivity. Qed.
Lemma KP_uc : forall f, KP (uc f). Proof. intros f w; reflexivity. Qed.
Lemma KP_us : forall f,
  (forall s, is_check (f s) = is_check s /\ is_wrap (f s) = is_wrap s /\ is_flags (f s) = is_flags s) -> KP (us f).
Proof. intros f H w. unfold us, pk5. cbn. destruct (H (w_s w)) as (-> & -> & ->). reflexivity. Qed.
Lemma KP_ur : forall f, (forall r, ir_out (f r) = ir_out r /\ ir_left (f r) = ir_left r) -> KP (ur f).
Proof. intros f H w. unfold ur, pk5. cbn. destruct (H (w_r w)) as (-> & ->). reflexivity. Qed.
Lemma KP_aleave : forall {A}, KP (@aleave A). Proof. intros A w; reflexivity. Qed.
Lemma KP_areturn : forall {A} rc, KP (@areturn A rc). Proof. intros A rc w; exact I. Qed.
Lemma KP_fun_run : forall {A} (g : iw -> A), KP (fun w => ARun (g w) w). Proof. intros A g w; reflexivity. Qed.
Lemma KP_PULLBYTE : KP PULLBYTE.
Proof. intros w. unfold PULLBYTE. destruct (ir_have (w_r w) =? 0); [reflexivity|]. unfold pk5; cbn. destruct (w_r w); reflexivity. Qed.
Lemma KP_NEEDBITS_k : forall k n, KP (NEEDBITS_k k n).
Proof.
  induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; [apply KP_aret|].
  apply KP_bind; [apply KP_gr|]. intros b. apply KP_if; [| apply KP_aret].
  apply KP_bind; [apply KP_PULLBYTE | intros ?; apply IH].
Qed.
Lemma KP_NEEDBITS : forall n, KP (NEEDBITS n). Proof. intros n. apply KP_NEEDBITS_k. Qed.
Lemma KP_BITS : forall n, KP (BITS n). Proof. intros n. apply KP_gr. Qed.
Lemma KP_HOLD : KP HOLD. Proof. apply KP_gr. Qed.
Lemma KP_DROPBITS : forall n, KP (DROPBITS n). Proof. intros n. apply KP_ur. intros []; split; reflexivity. Qed.
Lemma KP_INITBITS : KP INITBITS. Proof. apply KP_ur. intros []; split; reflexivity. Qed.
Lemma KP_BYTEBITS : KP BYTEBITS. Proof. apply KP_ur. intros []; split; reflexivity. Qed.
Lemma KP_set_mode : forall m, KP (set_mode m). Proof. intros m. apply KP_us. intros []; repeat split; reflexivity. Qed.
Lemma KP_set_msg : forall m, KP (set_msg m). Proof. intros m. apply KP_uc. Qed.
Lemma KP_go_bad : forall m, KP (go_bad m).
Proof. intros m. unfold go_bad. apply KP_bind; [apply KP_set_msg | intros ?; apply KP_set_mode]. Qed.
Lemma KP_set_lens : forall i v, KP (set_lens i v). Proof. intros i v. apply KP_us. intros []; repeat split; reflexivity. Qed.
Lemma KP_lens_repeat : forall copy len, KP (lens_repeat copy len).
Proof. intros copy len. apply KP_us. intros s. unfold lens_repeat. destruct (loopZ _ _ _) as [[lens have] x]. destruct s; repeat split; reflexivity. Qed.
Lemma KP_DECODE_k : forall k p index need, KP (DECODE_k k p index need).
Proof.
  induction k as [|k IH]; intros p index need; cbn [DECODE_k].
  - apply KP_bind; [apply KP_HOLD | intros h; apply KP_gs].
  - apply KP_bind; [apply KP_HOLD | intros h]. apply KP_bind; [apply KP_gr | intros b]. apply KP_bind; [apply KP_gs | intros here].
    apply KP_if; [apply KP_aret|]. apply KP_bind; [apply KP_PULLBYTE | intros ?; apply IH].
Qed.
Lemma KP_DECODE1 : forall p n, KP (DECODE1 p n). Proof. intros. apply KP_DECODE_k. Qed.
Lemma KP_DECODE2 : forall p l, KP (DECODE2 p l). Proof. intros. apply KP_DECODE_k. Qed.
Lemma KP_aux : forall iv f,
  (forall s, is_check (f s) = is_check s /\ is_wrap (f s) = is_wrap s /\ is_flags (f s) = is_flags s) -> KP (aux iv f).
Proof. intros iv f H. unfold aux. destruct (iv_aux iv); [apply KP_us; exact H | apply KP_aret]. Qed.
Lemma KP_set_back : forall iv v, KP (set_back iv v). Proof. intros iv v. apply KP_aux. intros []; repeat split; reflexivity. Qed.
Lemma KP_add_back : forall iv v, KP (add_back iv v). Proof. intros iv v. apply KP_aux. intros []; repeat split; reflexivity. Qed.

Lemma KO_us : forall f, KO (us f). Proof. intros f w; reflexivity. Qed.
Lemma KO_uc : forall f, KO (uc f). Proof. intros f w; reflexivity. Qed.
Lemma KO_ur : forall f, (forall r, ir_out (f r) = ir_out r /\ ir_left (f r) = ir_left r) -> KO (ur f).
Proof. intros f H w. unfold ur, ol. cbn. destruct (H (w_r w)) as (-> & ->). reflexivity. Qed.
Lemma KO_amodify : forall F, (forall w, w_r (F w) = w_r w) -> KO (amodify F).
Proof. intros F H w. unfold amodify, ol. rewrite H. reflexivity. Qed.
Lemma KO_RESTORE : KO (amodify RESTORE). Proof. apply KO_amodify. intros w; reflexivity. Qed.
Lemma KO_crc_input : forall copy, KO (crc_input copy). Proof. intros copy w; reflexivity. Qed.
Lemma KO_CRC2 : forall v, KO (CRC2 v). Proof. intros v. apply KO_us. Qed.
Lemma KO_CRC4 : forall v, KO (CRC4 v). Proof. intros v. apply KO_us. Qed.
Lemma KO_set_adler_check : forall v, KO (set_adler_check v).
Proof. intros v. unfold set_adler_check. apply KO_bind; [apply KO_us | intros ?; apply KO_uc]. Qed.
Lemma KO_aux : forall iv f, KO (aux iv f).
Proof. intros iv f. unfold aux. destruct (iv_aux iv); [apply KO_us | apply KO_of_KP, KP_aret]. Qed.

Lemma GE_outleft : GE (ur (fun r => irset_out r (ir_left r))).
Proof. intros w. unfold ur, eqo. cbn. destruct (w_r w); reflexivity. Qed.

Lemma NL_aret : forall {A} (a : A), NL (aret a). Proof. intros A a w w' X; discriminate X. Qed.
Lemma NL_gs : forall {A} (f : inflate_state -> A), NL (gs f). Proof. intros A f w w' X; discriminate X. Qed.
Lemma NL_gc : forall {A} (f : icall -> A), NL (gc f). Proof. intros A f w w' X; discriminate X. Qed.
Lemma NL_gr : forall {A} (f : iregs -> A), NL (gr f). Proof. intros A f w w' X; discriminate X. Qed.
Lemma NL_agets : forall {A} (f : iw -> A), NL (agets f). Proof. intros A f w w' X; discriminate X. Qed.
Lemma NL_aget : NL aget. Proof. intros w w' X; discriminate X. Qed.
Lemma NL_us : forall f, NL (us f). Proof. intros f w w' X; discriminate X. Qed.
Lemma NL_uc : forall f, NL (uc f). Proof. intros f w w' X; discriminate X. Qed.
Lemma NL_ur : forall f, NL (ur f). Proof. intros f w w' X; discriminate X. Qed.
Lemma NL_amodify : forall F, NL (amodify F). Proof. intros F w w' X; discriminate X. Qed.
Lemma NL_areturn : forall {A} rc, NL (@areturn A rc). Proof. intros A rc w w' X; discriminate X. Qed.
Lemma NL_set_mode : forall m, NL (set_mode m). Proof. intros m. apply NL_us. Qed.
Lemma NL_set_msg : forall m, NL (set_msg m). Proof. intros m. apply NL_uc. Qed.
Lemma NL_go_bad : forall m, NL (go_bad m).
Proof. intros m. unfold go_bad. apply NL_bind; [apply NL_set_msg | intros ?; apply NL_set_mode]. Qed.
Lemma NL_set_adler_check : forall v, NL (set_adler_check v).
Proof. intros v. unfold set_adler_check. apply NL_bind; [apply NL_us | intros ?; apply NL_uc]. Qed.
Lemma NL_DROPBITS : forall n, NL (DROPBITS n). Proof. intros n. apply NL_ur. Qed.
Lemma NL_INITBITS : NL INITBITS. Proof. apply NL_ur. Qed.
Lemma NL_BYTEBITS : NL BYTEBITS. Proof. apply NL_ur. Qed.
Lemma NL_BITS : forall n, NL (BITS n). Proof. intros n. apply NL_gr. Qed.
Lemma NL_HOLD : NL HOLD. Proof. apply NL_gr. Qed.
Lemma NL_CRC2 : forall v, NL (CRC2 v). Proof. intros v. apply NL_us. Qed.
Lemma NL_CRC4 : forall v, NL (CRC4 v). Proof. intros v. apply NL_us. Qed.
Lemma NL_aux : forall iv f, NL (aux iv f). Proof. intros iv f. unfold aux. destruct (iv_aux iv); [apply NL_us | apply NL_aret]. Qed.
Lemma NL_set_back : forall iv v, NL (set_back iv v). Proof. intros iv v. apply NL_aux. Qed.
Lemma NL_add_back : forall iv v, NL (add_back iv v). Proof. intros iv v. apply NL_aux. Qed.
Lemma NL_match_copy_step : forall from copy,
  NL (fun w => let '(ob, put, _, _) := match_copy (is_window (w_s w)) (ic_outbuf (w_c w), ir_put (w_r w), from, copy) in
               ARun tt (wset_r (wset_c w (icset_outbuf (w_c w) ob)) (irset_put (w_r w) put))).
Proof. intros from copy w w'. cbv beta. destruct (match_copy _ _) as [[[ob put] x3] x4]. intros X; discriminate X. Qed.
Lemma NL_fun_run : forall {A} (g : iw -> A), NL (fun w => ARun (g w) w).
Proof. intros A g w w' X; discriminate X. Qed.

End FXG.
Create HintDb lvdb discriminated.
#[export] Hint Resolve KP_aret KP_gs KP_gc KP_gr KP_agets KP_aget KP_uc KP_aleave KP_areturn KP_fun_run KP_PULLBYTE KP_NEEDBITS_k
  KP_NEEDBITS KP_BITS KP_HOLD KP_DROPBITS KP_INITBITS KP_BYTEBITS KP_set_mode KP_set_msg KP_go_bad KP_set_lens KP_lens_repeat
  KP_DECODE_k KP_DECODE1 KP_DECODE2 KP_set_back KP_add_back : lvdb.
#[export] Hint Resolve KO_us KO_uc KO_RESTORE KO_crc_input KO_CRC2 KO_CRC4 KO_set_adler_check KO_aux : lvdb.
#[export] Hint Resolve GE_outleft : lvdb.
#[export] Hint Resolve NL_aret NL_gs NL_gc NL_gr NL_agets NL_aget NL_us NL_uc NL_ur NL_amodify NL_areturn NL_set_mode NL_set_msg
  NL_go_bad NL_set_adler_check NL_DROPBITS NL_INITBITS NL_BYTEBITS NL_BITS NL_HOLD NL_CRC2 NL_CRC4 NL_aux NL_set_back NL_add_back
  NL_match_copy_step NL_fun_run : lvdb.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
End FXG.
Ltac kp1 :=
  lazymatch goal with
  | |- KP (abind _ _) => apply KP_bind; [ | intros ? ]
  | |- KP (if _ then _ else _) => apply KP_if
  | |- KP (match ?x with _ => _ end) => destruct x
  | |- KP (us _) => apply KP_us; intros []; repeat split; reflexivity
  | |- KP (aux _ _) => apply KP_aux; intros []; repeat split; reflexivity
  | |- KP (ur _) => apply KP_ur; intros []; split; reflexivity
  | |- KP _ => solve [auto 2 with lvdb nocore]
  end.
Ltac kpcrush := repeat kp1.
Ltac nl1 :=
  lazymatch goal with
  | |- NL (abind _ _) => apply NL_bind; [ | intros ? ]
  | |- NL (if _ then _ else _) => apply NL_if
  | |- NL (match ?x with _ => _ end) => destruct x
  | |- NL _ => solve [auto 2 with lvdb nocore]
  end.
Ltac nlcrush := repeat nl1.
Ltac ko1 :=
  lazymatch goal with
  | |- KO (abind _ _) => apply KO_bind; [ | intros ? ]
  | |- KO (if _ then _ else _) => apply KO_if
  | |- KO (match ?x with _ => _ end) => destruct x
  | |- KO (ur _) => apply KO_ur; intros []; split; reflexivity
  | |- KO _ => first [ solve [auto 2 with lvdb nocore] | apply KO_of_KP; solve [kpcrush] ]
  end.
Ltac kocrush := repeat ko1.
Ltac ge1 :=
  lazymatch goal with
  | |- GE (abind _ _) => first [ apply GE_bind1; [ solve [auto 2 with lvdb nocore] | intros ?; solve [kocrush] ]
                               | apply GE_bind2; [ solve [nlcrush] | intros ? ] ]
  | |- GE (if _ then _ else _) => apply GE_if
  | |- GE (match ?x with _ => _ end) => destruct x
  | |- GE _ => solve [auto 2 with lvdb nocore]
  end.
Ltac gecrush := repeat ge1.
Ltac gd1 :=
  lazymatch goal with
  | |- GD (abind _ _) => first [ apply GD_bind; [ solve [repeat gd1] | intros ? ] | apply GD_of_GE; solve [gecrush] ]
  | |- GD (if _ then _ else _) => apply GD_if
  | |- GD (match ?x with _ => _ end) => destruct x
  | |- GD _ => first [ apply GD_of_KP; solve [kpcrush] | apply GD_of_GE; solve [gecrush] | solve [auto 2 with lvdb nocore] ]
  end.
Ltac gdcrush := repeat gd1.
Ltac lv1 :=
  lazymatch goal with
  | |- LV (abind _ _) =>
      first [ apply LV_bindG; [ solve [gdcrush] | intros ? ]
            | apply LV_bindN; [ | intros ?; solve [nlcrush] ]
            | apply LV_of_NL; solve [nlcrush] ]
  | |- LV (if _ then _ else _) => apply LV_if
  | |- LV (match ?x with _ => _ end) => destruct x
  | |- LV _ => first [ solve [auto 2 with lvdb nocore] | apply LV_of_KP; solve [kpcrush] | apply LV_of_NL; solve [nlcrush] ]
  end.
Ltac lvcrush := repeat lv1.
Ltac le1 :=
  lazymatch goal with
  | |- LE (abind _ _) =>
      first [ apply LE_bind; [ solve [kocrush] | intros ? ]
            | apply LE_of_LV; solve [lvcrush]
            | apply LE_of_NL; solve [nlcrush] ]
  | |- LE (if _ then _ else _) => apply LE_if
  | |- LE (match ?x with _ => _ end) => destruct x
  | |- LE _ => first [ solve [auto 2 with lvdb nocore] | apply LE_of_KO; solve [kocrush] | apply LE_of_LV; solve [lvcrush]
                     | apply LE_of_NL; solve [nlcrush] ]
  end.
Ltac lecrush := repeat le1.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section Arms.
  Variable iv : ivariant.
  Variable flush : Z.

  Lemma KP_codelens_body : KP codelens_body.
  Proof. unfold codelens_body. kpcrush. Qed.
  Lemma KP_codelens_while : forall k, KP (codelens_while k).
  Proof.
    induction k as [|k IH]; cbn [codelens_while]; [apply KP_aret|].
    apply KP_bind; [apply KP_gs | intros s]. apply KP_if; [| apply KP_aret].
    apply KP_bind; [apply KP_codelens_body | intros c]. apply KP_if; [exact IH | apply KP_aret].
  Qed.
  Lemma KP_lenlens_while1 : forall k, KP (lenlens_while1 k).
  Proof.
    induction k as [|k IH]; cbn [lenlens_while1]; [apply KP_aret|].
    apply KP_bind; [apply KP_gs | intros s]. apply KP_if; [| apply KP_aret]. kpcrush.
  Qed.
  Lemma KP_lenlens_while2 : forall k, KP (lenlens_while2 k).
  Proof.
    induction k as [|k IH]; cbn [lenlens_while2]; [apply KP_aret|].
    apply KP_bind; [apply KP_gs | intros s]. apply KP_if; [| apply KP_aret]. kpcrush.
  Qed.
  Lemma KO_name_like : forall flag, KO (name_like flag).
  Proof. intros flag. unfold name_like. kocrush. Qed.
  Hint Resolve KP_codelens_body KP_codelens_while KP_lenlens_while1 KP_lenlens_while2 KO_name_like : lvdb.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma lv_DONE : LV (arm_DONE). Proof. unfold arm_DONE. lvcrush. Qed.
  Lemma kp_LENGTH : KP (arm_LENGTH). Proof. unfold arm_LENGTH. kpcrush. Qed.
  Hint Resolve kp_LENGTH : lvdb.
  Lemma lv_LENGTH : LV (arm_LENGTH). Proof. apply LV_of_KP. apply kp_LENGTH. Qed.
  Lemma lv_CHECK : LV arm_CHECK. Proof. unfold arm_CHECK. lvcrush. Qed.
  Lemma lv_LIT : LV (arm_LIT). Proof. unfold arm_LIT. lvcrush. Qed.
  Lemma lv_MATCH : LV (arm_MATCH iv). Proof. unfold arm_MATCH. lvcrush. Qed.
  Hint Resolve lv_MATCH : lvdb.
  Lemma lv_DISTEXT : LV (arm_DISTEXT iv). Proof. unfold arm_DISTEXT. lvcrush. Qed.
  Hint Resolve lv_DISTEXT : lvdb.
  Lemma lv_DIST : LV (arm_DIST iv). Proof. unfold arm_DIST. lvcrush. Qed.
  Hint Resolve lv_DIST : lvdb.
  Lemma lv_LENEXT : LV (arm_LENEXT iv). Proof. unfold arm_LENEXT. lvcrush. Qed.
  Hint Resolve lv_LENEXT : lvdb.
  Lemma lv_LEN : LV (arm_LEN iv). Proof. unfold arm_LEN. lvcrush. Qed.
  Hint Resolve lv_LEN : lvdb.
  Lemma lv_LEN_ : LV (arm_LEN_ iv). Proof. unfold arm_LEN_. lvcrush. Qed.
  Hint Resolve lv_LEN_ : lvdb.
  Lemma lv_CODELENS : LV (arm_CODELENS iv flush). Proof. unfold arm_CODELENS. lvcrush. Qed.
  Hint Resolve lv_CODELENS : lvdb.
  Lemma lv_LENLENS : LV (arm_LENLENS iv flush). Proof. unfold arm_LENLENS. lvcrush. Qed.
  Hint Resolve lv_LENLENS : lvdb.
  Lemma lv_TABLE : LV (arm_TABLE iv flush). Proof. unfold arm_TABLE. lvcrush. Qed.
  Lemma lv_COPY : LV (arm_COPY). Proof. unfold arm_COPY. lvcrush. Qed.
  Hint Resolve lv_COPY : lvdb.
  Lemma lv_COPY_ : LV (arm_COPY_). Proof. unfold arm_COPY_. lvcrush. Qed.
  Hint Resolve lv_COPY_ : lvdb.
  Lemma lv_STORED : LV (arm_STORED iv flush). Proof. unfold arm_STORED. lvcrush. Qed.
  Lemma kp_TYPEDO : KP (arm_TYPEDO iv flush). Proof. unfold arm_TYPEDO. kpcrush. Qed.
  Hint Resolve kp_TYPEDO : lvdb.
  Lemma kp_TYPE : KP (arm_TYPE iv flush). Proof. unfold arm_TYPE. kpcrush. Qed.
  Hint Resolve kp_TYPE : lvdb.
  Lemma lv_TYPEDO : LV (arm_TYPEDO iv flush). Proof. apply LV_of_KP, kp_TYPEDO. Qed.
  Lemma lv_TYPE : LV (arm_TYPE iv flush). Proof. apply LV_of_KP, kp_TYPE. Qed.
  Lemma lv_BAD : LV (arm_BAD). Proof. unfold arm_BAD. lvcrush. Qed.
  Lemma lv_MEM : LV (arm_MEM). Proof. unfold arm_MEM. lvcrush. Qed.
  Lemma lv_SYNC : LV (arm_SYNC). Proof. unfold arm_SYNC. lvcrush. Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma ko_HCRC : KO (arm_HCRC). Proof. unfold arm_HCRC. kocrush. Qed.
  Hint Resolve ko_HCRC : lvdb.
  Lemma ko_COMMENT : KO (arm_COMMENT). Proof. unfold arm_COMMENT. kocrush. Qed.
  Hint Resolve ko_COMMENT : lvdb.
  Lemma ko_NAME : KO (arm_NAME). Proof. unfold arm_NAME. kocrush. Qed.
  Hint Resolve ko_NAME : lvdb.
  Lemma ko_EXTRA : KO (arm_EXTRA). Proof. unfold arm_EXTRA. kocrush. Qed.
  Hint Resolve ko_EXTRA : lvdb.
  Lemma ko_EXLEN : KO (arm_EXLEN). Proof. unfold arm_EXLEN. kocrush. Qed.
  Hint Resolve ko_EXLEN : lvdb.
  Lemma ko_OS : KO (arm_OS). Proof. unfold arm_OS. kocrush. Qed.
  Hint Resolve ko_OS : lvdb.
  Lemma ko_TIME : KO (arm_TIME). Proof. unfold arm_TIME. kocrush. Qed.
  Hint Resolve ko_TIME : lvdb.
  Lemma ko_FLAGS : KO (arm_FLAGS). Proof. unfold arm_FLAGS. kocrush. Qed.
  Hint Resolve ko_FLAGS : lvdb.
  Lemma ko_HEAD : KO (arm_HEAD iv). Proof. unfold arm_HEAD. kocrush. Qed.
  Lemma ko_DICT : KO (arm_DICT iv flush). Proof. unfold arm_DICT. kocrush. Qed.
  Hint Resolve ko_DICT : lvdb.
  Lemma ko_DICTID : KO (arm_DICTID iv flush). Proof. unfold arm_DICTID. kocrush. Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Hint Resolve lv_DONE lv_LENGTH lv_CHECK lv_LIT lv_TABLE lv_STORED lv_TYPEDO lv_TYPE lv_BAD lv_MEM lv_SYNC : lvdb.
  Hint Resolve ko_HEAD ko_DICTID : lvdb.

  Ltac mode_le := cbv; discriminate.

  Theorem dispatch_leave : forall w w',
    (is_mode (w_s w) <= DICT -> eqo w) ->
    dispatch iv flush w = ALeave w' -> LVR w w'.
  Proof.
    intros w w' Heq. cbn [dispatch abind gs].
    repeat lazymatch goal with
      | |- (if is_mode (w_s w) =? ?c then _ else _) w = _ -> _ => destruct (Z.eqb_spec (is_mode (w_s w)) c) as [?Em|?Nm]
      end.
    all: intros E.
    all: first [ refine ((_ : LV _) w w' E); solve [auto 2 with lvdb nocore]
               | left; refine (LE_of_KO _ (_ : KO _) w w' (Heq _) E); [solve [auto 2 with lvdb nocore] | rewrite Em; mode_le] ].
  Qed.
End Arms.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section LoopCk.
  Variables (iv : ivariant) (flush NI NO WN TOT0 : Z).
  Hypothesis NI32 : 0 <= NI < 2 ^ 32.
  Hypothesis NO32 : 0 <= NO < 2 ^ 32.
  Hypothesis DISPATCH : dispatch_okc_stmt.   (* E9p (      ): dispatch_ok over pinvc, named (       ) *)
  Local Abbreviation pinv := (pinvc NI NO WN TOT0).

  Definition CKA (w : iw) : Prop :=
    ir_out (w_r w) <> ir_left (w_r w) -> Z.land (is_wrap (w_s w)) 4 <> 0 -> is_flags (w_s w) = 0 -> ck_adl (is_check (w_s w)).

  Lemma CKA_of_pinv : forall w, pinv w -> CKA w.
  Proof.
    intros w (_ & _ & _ & _ & _ & CI & _). unfold cinv in CI. destruct CI as (_ & _ & _ & H & _).
    intros A B C. apply H; [| exact B | exact C]. intros X; apply A; symmetry; exact X.
  Qed.
  Lemma eqo_of_pinv : forall w, pinv w -> is_mode (w_s w) <= DICT -> eqo w.
  Proof. intros w (_ & _ & _ & _ & _ & CI & _) Hm. unfold cinv in CI. destruct CI as (_ & H & _). exact (H Hm). Qed.
  Lemma CKA_LVR : forall w w', CKA w -> LVR w w' -> CKA w'.
  Proof.
    intros w w' H [E|E].
    - intros A; exfalso; exact (A E).
    - unfold pk5 in E. injection E as E1 E2 E3 E4 E5. unfold CKA in *. rewrite E1, E2, E3, E4, E5. exact H.
  Qed.

  Theorem inf_loop_leave : forall w w', pinv w -> inf_loop iv flush w = (SLeave, w') -> CKA w'.
  Proof.
    intros w w' PI. rewrite (inf_loop_iter iv flush). generalize (Z.to_nat (gfuel w)) as n. intros n. revert w w' PI.
    induction n as [|n IH]; intros w w' PI E.
    - cbn in E. injection E as <-. exact (CKA_of_pinv w PI).
    - rewrite iterK_gstep_S in E. destruct (DISPATCH iv flush NI NO WN TOT0 NI32 NO32 w PI) as [_ A].
      destruct (dispatch iv flush w) as [u w1|w1|rc w1] eqn:ED; cbn [apostc] in A.
      + exact (IH w1 w' (proj1 A) E).
      + injection E as <-. exact (CKA_LVR w w1 (CKA_of_pinv w PI) (dispatch_leave iv flush w w1 (eqo_of_pinv w PI) ED)).
      + discriminate E.
  Qed.
End LoopCk.
End FXG.
End InflLv.
Export InflLv.

Module Infl6A.
(* [comment removed for export] *)
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.CatExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.CatSim.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.SeqExec.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.StoreOk.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Hoare.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.StepTac.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1.SymEx2Expr.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1.SymEx2.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1.SymEx2Tac.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1.MemRel.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1.SymAux.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1.RomRead.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.Prog.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.ZIface.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.InflateState.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.InflateFast.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.InflateArms.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.Inflate.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.InflateInv.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.InflateInvKit.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.InflateInvRun.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.InflateInvApi.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.InflateInvCall.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.HarnessKit.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel.HarnessFacts.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Segs6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.Callee6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S.ISLayout.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi.IS6P.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S.InflMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P.InflRod6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P.InflCtx6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P.InflArmLib6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P.InflArmLib6bp.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P.InflNeed6p.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P.InflDisp6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import L1SymSplitArm6p.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache.
(*     (         , step 2 of         's method): open disjunctions hidden from lia over each walk, shown again after it *)
Definition lia_hid_infl6p (P : Prop) : Prop := P.
Ltac hide_disj_infl6p := repeat match goal with
  | H : ?A \/ ?B |- _ => change (lia_hid_infl6p (A \/ B)) in H
  (* also non-dependent Prop implications (`P -> Q \/ R`, `x <> y`): lia case-splits on them too *)
  | H : ?A -> ?B |- _ => lazymatch type of A with Prop => lazymatch type of B with Prop => change (lia_hid_infl6p (A -> B)) in H end end
  end.
Ltac unhide_disj_infl6p := unfold lia_hid_infl6p in *.
Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.
(* [comment removed for export] *)

Lemma zrange : forall (P : Z -> Prop) (lo : Z) (n : nat),
  (forall i : nat, (i < n)%nat -> P (lo + Z.of_nat i)) -> forall m, lo <= m < lo + Z.of_nat n -> P m.
Proof.
  intros P lo n H m Hm. replace m with (lo + Z.of_nat (Z.to_nat (m - lo))) by lia. apply H. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

End FXG.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma saved_slots_bv : forall (P : reg -> Z -> Prop),
  P 1%bv 216 -> P 8%bv 208 -> P 9%bv 200 -> P 18%bv 192 -> P 19%bv 184 -> P 20%bv 176 -> P 21%bv 168 ->
  P 22%bv 160 -> P 23%bv 152 -> P 24%bv 144 -> P 25%bv 136 -> P 26%bv 128 -> P 27%bv 120 ->
  forall r o, In (r, o) saved_slots -> P (Z_to_bv 5 r) o.
Proof.
  intros P A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 r o Hin. cbn in Hin.
  repeat (destruct Hin as [Hin|Hin];
    [ injection Hin as <- <-;
      lazymatch goal with |- P (Z_to_bv 5 ?k) _ =>
        first [ replace (Z_to_bv 5 k : reg) with (1%bv : reg) by (apply bv_eq; reflexivity); exact A1
              | replace (Z_to_bv 5 k : reg) with (8%bv : reg) by (apply bv_eq; reflexivity); exact A2
              | replace (Z_to_bv 5 k : reg) with (9%bv : reg) by (apply bv_eq; reflexivity); exact A3
              | replace (Z_to_bv 5 k : reg) with (18%bv : reg) by (apply bv_eq; reflexivity); exact A4
              | replace (Z_to_bv 5 k : reg) with (19%bv : reg) by (apply bv_eq; reflexivity); exact A5
              | replace (Z_to_bv 5 k : reg) with (20%bv : reg) by (apply bv_eq; reflexivity); exact A6
              | replace (Z_to_bv 5 k : reg) with (21%bv : reg) by (apply bv_eq; reflexivity); exact A7
              | replace (Z_to_bv 5 k : reg) with (22%bv : reg) by (apply bv_eq; reflexivity); exact A8
              | replace (Z_to_bv 5 k : reg) with (23%bv : reg) by (apply bv_eq; reflexivity); exact A9
              | replace (Z_to_bv 5 k : reg) with (24%bv : reg) by (apply bv_eq; reflexivity); exact A10
              | replace (Z_to_bv 5 k : reg) with (25%bv : reg) by (apply bv_eq; reflexivity); exact A11
              | replace (Z_to_bv 5 k : reg) with (26%bv : reg) by (apply bv_eq; reflexivity); exact A12
              | replace (Z_to_bv 5 k : reg) with (27%bv : reg) by (apply bv_eq; reflexivity); exact A13 ]
      end
    |]).
  destruct Hin.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section Call.
  Variable v : icv.
  Hypothesis C : ictx v.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Definition LXS (s : inflate_state) : Prop :=
    (((is_wrap s = 5 \/ is_wrap s = 1) \/ (is_wrap s = 0 /\ 8 <= is_wbits s)) \/ (is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7))   (* E10 (      ): + raw; E12: + gzip / auto-detect *)
    /\ ((is_wbits s = 0 /\ (is_mode s = HEAD \/ is_mode s = BAD)) \/ 8 <= is_wbits s <= 23)   (* E9z (      ): + windowBits 0 before a header; E9: was = 15 *)
    /\ live_mode (is_mode s)
    /\ (is_flags s = 0 \/ (is_flags s = -1 /\ (is_mode s = HEAD \/ is_mode s = BAD)) \/ (is_flags s = -1 /\ is_wrap s = 0)
        \/ ((is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7) /\ - 2 ^ 31 <= is_flags s < 2 ^ 31))   (* E10: raw keeps -1; E12: gzip flags *)
    /\ (is_havedict s = 0 \/ is_havedict s = 1)                              
    /\ bk_ok (is_mode s) (is_back s)
    /\ (is_mode s = FLAGS -> is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7).   (* E12 (      ): LX's FLAGS clause *)

  (** E9z (      ): LXS's window bits at a state the loop reaches: the model's range (SRNGq, InflWb0.sr_wb) and LX's *)
  (** E9z window (      ): LX's wbits clause now has LXS's shape, so this is the identity (kept for its callers) *)
  Lemma lxs_wb_of : forall s, SRNGq s -> (((is_wrap s = 5 \/ is_wrap s = 1) \/ (is_wrap s = 0 /\ 8 <= is_wbits s)) \/ (is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7)) -> live_mode (is_mode s) ->
    ((is_wbits s = 0 /\ (is_mode s = HEAD \/ is_mode s = BAD)) \/ 8 <= is_wbits s <= 23) ->
    (is_wbits s = 0 /\ (is_mode s = HEAD \/ is_mode s = BAD)) \/ 8 <= is_wbits s <= 23.
  Proof. intros s _ _ _ H. exact H. Qed.

  (** E9z window (      ): a J6U call state satisfies        's WCL (r6): LXS's wrap and wbits parts give the wrap and
      the mode, WIN0 the window *)
  Lemma wcl_of : win0_stmt -> forall s, UIc s ->
    (((is_wrap s = 5 \/ is_wrap s = 1) \/ (is_wrap s = 0 /\ 8 <= is_wbits s)) \/ (is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7)) ->   (* E12: + gzip *)
    ((is_wbits s = 0 /\ (is_mode s = HEAD \/ is_mode s = BAD)) \/ 8 <= is_wbits s <= 23) -> WCL s.
  Proof.
    intros W0 s U Lw Lb E.
    assert (Hw : is_wrap s <> 0) by (clear - Lw E; lia).
    split; [exact Hw|]. split; [| exact (W0 s U Hw E)].
    destruct Lb as [(_ & [M|M]) | B]; [left; exact M | right; rewrite M; lia | lia].
  Qed.

  (* [comment removed for export] *)
  Record CMEM (s : inflate_state) (c : icall) (M : word -> option byte) : Prop := CM {
    cm_rod : rod6p_clear M;
    cm_sc : is6_scalars M (cv_S v) (ISP (cv_ZP v) (cv_WB v)) (iset_head s (cv_hd v));
    cm_lens : cells DPImg.psegs M (cv_S v + 168) 2 2 320 (arr_get (is_lens s));
    cm_work : cells DPImg.psegs M (cv_S v + 808) 2 2 288 (arr_get (is_work s));
    cm_codes : cells DPImg.psegs M (cv_S v + 1384) 4 4 1444 (arr_get (is_codes s));
    cm_win : cv_WN v <> 0 -> cells DPImg.psegs M (cv_WB v) 1 1 (cv_WN v) (arr_get (is_window s));
    cm_in : cells DPImg.psegs M (cv_I0 v) 1 1 (cv_NI v) (arr_get (ic_input c));
    cm_out : cells DPImg.psegs M (cv_P0 v) 1 1 (ic_next_out c) (arr_get (ic_outbuf c));
    cm_zs : izs6p v M c;
    cm_map_f : mapped M (cv_sp v - INF_FRAME - INF_SCRATCH) (INF_FRAME + INF_SCRATCH);
    cm_map_Z : mapped M (cv_ZP v) 112;
    cm_map_S : mapped M (cv_S v) 7176;
    cm_map_P : mapped M (cv_P0 v) (cv_NO v);
    cm_map_W : cv_WN v <> 0 -> mapped M (cv_WB v) (cv_WN v) }.

  Lemma LMEM_of_CMEM : forall s c r M,
    CMEM s c M -> iframe6p v M -> cell DPImg.psegs M (cv_sp v - INF_FRAME + 80) 8 (ir_out r) ->   (* [comment removed for export] *)
    ir_put r = ic_next_out c -> LMEM v (mkW s c r) M.
  Proof.
    intros s c r M HM HF HO Hp. destruct HM. constructor; cbn [w_s w_c w_r]; rewrite ?Hp; assumption.
  Qed.
(* [comment removed for export] *)

  Ltac open_cmem HM :=
    pose proof (cm_rod _ _ _ HM) as Mrod; pose proof (cm_sc _ _ _ HM) as Msc; pose proof (cm_lens _ _ _ HM) as Mlens;
    pose proof (cm_work _ _ _ HM) as Mwork; pose proof (cm_codes _ _ _ HM) as Mcodes; pose proof (cm_win _ _ _ HM) as Mwin;
    pose proof (cm_in _ _ _ HM) as Minp; pose proof (cm_out _ _ _ HM) as Mout; pose proof (cm_zs _ _ _ HM) as Mzs;
    pose proof (cm_map_f _ _ _ HM) as Mmap_f; pose proof (cm_map_Z _ _ _ HM) as Mmap_Z; pose proof (cm_map_S _ _ _ HM) as Mmap_S;
    pose proof (cm_map_P _ _ _ HM) as Mmap_P; pose proof (cm_map_W _ _ _ HM) as Mmap_W;
    unfold INF_FRAME, INF_SCRATCH in Mmap_f.

  (* [comment removed for export] *)
  Lemma CMEM_agree_frame : forall s c M M',
    CMEM s c M -> 0 <= ic_next_out c <= cv_NO v ->
    agree_out [(cv_sp v - INF_FRAME, INF_FRAME)] M M' -> (forall x, M x <> None -> M' x <> None) ->
    CMEM s c M'.
  Proof.
    intros s c M M' HM Hput Hag Hg.
    open_ictx C. open_cmem HM. unfold INF_FRAME in Hag.
    assert (DJ : forall a n, (cv_sp v <= a \/ a + n <= cv_sp v - 224) -> disj_franges [(cv_sp v - 224, 224)] a n).
    { intros a n Ha x Hx [Hin|Hin]; [cbn in Hin; lia | exact Hin]. }
    constructor.
    - intros x Hx. rewrite (Hag x); [exact (Mrod x Hx)|]. intros [Hin|Hin]; [| exact Hin]. unfold ROD6P_LO, ROD6P_HI in Hx. clear - Hx Hin Csp. lia.
    - unfold is6_scalars in *. eapply (fields_agree_out DPImg.psegs _ M M' _ is6_layout _ is6_SIZE Msc is6_layout_within Hag); [| lia | unfold is6_SIZE; lia].
      apply DJ. unfold sep in CfS. unfold is6_SIZE. clear - CfS CS. lia.
    - eapply (cells_agree_out DPImg.psegs _ M M'); [exact Hag | apply DJ; unfold sep in CfS; clear - CfS CS; lia | cbn; lia | lia | lia | exact Mlens].
    - eapply (cells_agree_out DPImg.psegs _ M M'); [exact Hag | apply DJ; unfold sep in CfS; clear - CfS CS; lia | cbn; lia | lia | lia | exact Mwork].
    - eapply (cells_agree_out DPImg.psegs _ M M'); [exact Hag | apply DJ; unfold sep in CfS; clear - CfS CS; lia | cbn; lia | lia | lia | exact Mcodes].
    - intros HW. eapply (cells_agree_out DPImg.psegs _ M M'); [exact Hag | apply DJ; unfold sep in CfW; clear - CfW CWB HW; lia | cbn; lia | lia | lia | exact (Mwin HW)].
    - destruct (Z.eq_dec (cv_NI v) 0) as [E|E].
      + intros i Hi. exfalso. lia.
      + eapply (cells_agree_out DPImg.psegs _ M M'); [exact Hag | apply DJ; specialize (CfI ltac:(lia)); unfold sep in CfI; clear - CfI CI0 E; lia | cbn; lia | lia | lia | exact Minp].
    - destruct (Z.eq_dec (cv_NO v) 0) as [E|E].
      + intros i Hi. exfalso. lia.
      + eapply (cells_agree_out DPImg.psegs _ M M'); [exact Hag | apply DJ; specialize (CfP ltac:(lia)); unfold sep in CfP; clear - CfP CP0 E Hput; lia | cbn; lia | lia | lia | exact Mout].
    - eapply (izs6p_agree v C _ M M' c Mzs Hag). apply DJ. unfold sep in CfZ. clear - CfZ CZP. lia.
    - intros x Hx. apply Hg. apply Mmap_f. exact Hx.
    - intros x Hx. apply Hg. apply Mmap_Z. exact Hx.
    - intros x Hx. apply Hg. apply Mmap_S. exact Hx.
    - intros x Hx. apply Hg. apply Mmap_P. exact Hx.
    - intros HW x Hx. apply Hg. apply (Mmap_W HW). exact Hx.
  Qed.

  (* [comment removed for export] *)
  Lemma CMEM_mode : forall s c M m,
    CMEM s c M -> 0 <= ic_next_out c <= cv_NO v ->
    CMEM (iset_mode s m) c (wbytes M (zw (cv_S v + 8)) (Z_to_le_bytes 4 m)).
  Proof.
    intros s c M m HM Hput. open_ictx C. open_cmem HM. unfold mapped in *.
    constructor.
    - intros x Hx. rewrite wbytes_inside; [exact (Mrod x Hx) | lia | cbn; lia |]. unfold offimg, IMG6P_TOP in CoS. unfold ROD6P_LO, ROD6P_HI in Hx. clear - Hx CoS CS. cbn. lia.
    - apply (is6p_upd_mode_h M (cv_S v) _ s m Msc); [clear - CS; lia | unfold is6_SIZE; clear - CS; lia].
    - replace (is_lens (iset_mode s m)) with (is_lens s) by (destruct s; reflexivity).
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Mlens); cbn; lia.
    - replace (is_work (iset_mode s m)) with (is_work s) by (destruct s; reflexivity).
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Mwork); cbn; lia.
    - replace (is_codes (iset_mode s m)) with (is_codes s) by (destruct s; reflexivity).
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Mcodes); cbn; lia.
    - intros HW. replace (is_window (iset_mode s m)) with (is_window s) by (destruct s; reflexivity).
      apply (cells_write_other _ _ _ _ _ _ _ _ _ (Mwin HW)); cbn; try lia. unfold sep in CSW. clear - CSW CS CWB HW. lia.
    - destruct (Z.eq_dec (cv_NI v) 0) as [E|E]; [intros i Hi; exfalso; lia|].
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Minp); cbn; try lia. specialize (CSI ltac:(lia)). unfold sep in CSI. clear - CSI CS CI0. lia.
    - destruct (Z.eq_dec (cv_NO v) 0) as [E|E]; [intros i Hi; exfalso; lia|].
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Mout); cbn; try lia. specialize (CSP ltac:(lia)). unfold sep in CSP. clear - CSP CS CP0 Hput. lia.
    - open_zs Mzs. unfold izs6p. repeat match goal with |- _ /\ _ => split end;
        (eapply cell_write_other; [eassumption | lia | cbn; lia | lia | cbn; lia | unfold sep in CZS; clear - CZS CS CZP; cbn; lia]).
    - intros x Hx. apply wbytes_grows. apply Mmap_f. exact Hx.
    - intros x Hx. apply wbytes_grows. apply Mmap_Z. exact Hx.
    - intros x Hx. apply wbytes_grows. apply Mmap_S. exact Hx.
    - intros x Hx. apply wbytes_grows. apply Mmap_P. exact Hx.
    - intros HW x Hx. apply wbytes_grows. apply (Mmap_W HW). exact Hx.
  Qed.

  (* [comment removed for export] *)
  Definition FRM : franges := [(cv_sp v - INF_FRAME, INF_FRAME)].
  Lemma agree_frame_store : forall F M M' (b : Z) bs,
    agree_out ((cv_sp v - INF_FRAME, INF_FRAME) :: F) M M' ->
    cv_sp v - INF_FRAME <= b -> b + Z.of_nat (length bs) <= cv_sp v ->
    agree_out ((cv_sp v - INF_FRAME, INF_FRAME) :: F) M (wbytes M' (zw b) bs).
  Proof.
    intros F M M' b bs Hag H1 H2. pose proof (ic_sp _ C) as Csp. unfold INF_FRAME, INF_SCRATCH, IMG6P_TOP in *.
    apply agree_out_wbytes; [exact Hag | lia | lia |]. apply sub_franges_here; lia.
  Qed.
  Lemma agree_mode_store : forall M M' bs,
    agree_out [(cv_sp v - INF_FRAME, INF_FRAME); (cv_S v + 8, 4)] M M' -> Z.of_nat (length bs) = 4 ->
    agree_out [(cv_sp v - INF_FRAME, INF_FRAME); (cv_S v + 8, 4)] M (wbytes M' (zw (cv_S v + 8)) bs).
  Proof.
    intros M M' bs Hag Hl. pose proof (ic_S _ C) as CS.
    apply agree_out_wbytes; [exact Hag | lia | lia |]. apply sub_franges_later. apply sub_franges_here; lia.
  Qed.
  (* [comment removed for export] *)
  (*      (      ): one level of agree_tower (the same cases, the recursive call left as the first goal) *)
  Ltac agree_step :=
    rewrite ?word_le_Z;
    lazymatch goal with
    | |- agree_out _ ?a ?a => apply agree_out_refl
    | |- agree_out _ _ (wbytes _ (zw (cv_S _ + 8)) _) => apply agree_mode_store; [ | reflexivity]
    | |- agree_out _ _ (wbytes _ _ _) =>
        apply agree_frame_store; [ | unfold INF_FRAME; cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ]; lia
                                   | unfold INF_FRAME; cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ]; lia]
    end.
  Ltac agree_tower :=
    rewrite ?word_le_Z;
    lazymatch goal with
    | |- agree_out _ ?a ?a => apply agree_out_refl
    | |- agree_out _ _ (wbytes _ (zw (cv_S _ + 8)) _) => apply agree_mode_store; [agree_tower | reflexivity]
    | |- agree_out _ _ (wbytes _ _ _) =>
        apply agree_frame_store; [agree_tower | unfold INF_FRAME; cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ]; lia
                                             | unfold INF_FRAME; cbn [length Z_to_le_bytes Z.of_nat Pos.of_succ_nat Pos.succ]; lia]
    end.
  Ltac grows_loop Hx :=
    lazymatch type of Hx with ?m0 ?x <> None =>
      lazymatch goal with
      | |- m0 x <> None => exact Hx
      | |- wbytes _ _ _ x <> None => apply wbytes_grows; grows_loop Hx
      end
    end.
  Ltac grows_tower := let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; grows_loop Hx.

  (* [comment removed for export] *)
  Ltac iframe_tower :=
    unfold iframe6p, INF_FRAME; split;
    [ lazymatch goal with |- forall r o, In (r, o) saved_slots -> cell DPImg.psegs ?Mx (?base + o) 8 _ =>
        apply (saved_slots_bv (fun (r : reg) (o : Z) => cell DPImg.psegs Mx (base + o) 8 (bv_unsigned (getr (cv_R0 v) r)))) end;
      first [tower_cell | match goal with |- ?G => idtac "IFRS LEFT" G end]
    | repeat match goal with |- _ /\ _ => split end; rewrite ?Z.add_0_r; first [tower_cell | match goal with |- ?G => idtac "IFR LEFT" G end] ].
  (*     (         ): iframe_tower in sentences: ifr_head (the saved slots, and the 12 cells split), then one ifr_cell
     sentence per cell, last goal first (iframe_tower was 6.2 s u in one sentence) *)
  Ltac ifr_cell := first [tower_cell | match goal with |- ?G => idtac "IFR LEFT" G end].
  (* (the 13 saved-slot goals of saved_slots_bv and the 12 cells: 25 goals, each closed by its own ifr_cell sentence) *)
  Ltac ifr_head :=
    unfold iframe6p, INF_FRAME; split;
    [ lazymatch goal with |- forall r o, In (r, o) saved_slots -> cell DPImg.psegs ?Mx (?base + o) 8 _ =>
        apply (saved_slots_bv (fun (r : reg) (o : Z) => cell DPImg.psegs Mx (base + o) 8 (bv_unsigned (getr (cv_R0 v) r)))) end
    | repeat match goal with |- _ /\ _ => split end; rewrite ?Z.add_0_r ].

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
  Definition ilP : cfg := ilSx [(addr! (AddrP.f_inflate + 0x174))] [].
  (* [comment removed for export] *)
  Definition pro_pins : list (Z * expr) := [(2, EAdd (EVar 32%nat) (ELit 224)); (10, EVar 34%nat); (11, EVar 35%nat)].
  Definition pro_rds : list (option expr) :=
    [RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 33%nat); RVal (EVar 34%nat); RVal (EVar 45%nat);
     RVal (EAdd (EVar 37%nat) (EVar 38%nat)); RVal (EAdd (EVar 43%nat) (EVar 44%nat));
     RVal (EVar 36%nat); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat)].
  Definition W1Mp (s : inflate_state) (c : icall) : iw :=
    wset_r (W1M s c) (irset_in (w_r (W1M s c)) (ic_avail_in c + IPAD)).

  (*      (      ): hides a case fact from lia (lia ignores l1_hide _); used by conversion only *)
  Local Definition l1_hide (P : Prop) : Prop := P.
  (*      (      ,          block): pro_run's Qed split; this lemma is its is_mode s = TYPE case (statement = pro_run's
     premises plus that fact, L1E0); the proof is pro_run's text for that case *)
  Lemma pro_run_T : forall s (c : icall) M,
    CMEM s c M ->
    HEAD <= is_mode s <= MEM -> 0 <= is_bits s < 64 -> 0 <= is_hold s < 2 ^ 64 ->
    ic_avail_in c = cv_NI v - IPAD -> ic_avail_out c = cv_NO v -> ic_next_in c = IPAD -> ic_next_out c = 0 ->
    0 < cv_fa v -> 0 < cv_ff v ->
    getr (cv_R0 v) 2 = zw (cv_sp v) -> getr (cv_R0 v) 10 = zw (cv_ZP v) -> getr (cv_R0 v) 11 = zw (cv_flush v) ->
    is_mode s = TYPE ->
    let s1 := s_entryM s in
    let w1 := W1Mp s c in
    exists R1 M1,
      msteps DPImg.psegs (mkst (cv_R0 v) (Z_to_bv 64 pc6p_inflate) M s6p_rom) (mkst R1 (Z_to_bv 64 (arm6p_pc (is_mode s1))) M1 s6p_rom)
      /\ LMEM v w1 M1 /\ RETC v w1 M1 /\ LFIX v R1 /\ LVARS v w1 R1 /\ getr R1 9 = zw (-3)
      /\ agree_out [(cv_sp v - INF_FRAME, INF_FRAME); (cv_S v + 8, 4)] M M1
      /\ (forall x, M x <> None -> M1 x <> None).
  Proof.
    intros s c M HM Hmode Hbits Hhold Hai Hao Hni Hno HFA HFF G2 G10 G11 L1E0. match type of L1E0 with ?T => change (l1_hide T) in L1E0 end. cbv zeta.
    open_ictx C. pose proof HM as HM0. open_cmem HM. open_zs Mzs. unfold mapped in *.
    pose proof (is6p_strm_h _ _ _ _ Msc) as C0. cbn [q_strm] in C0. rewrite Z.add_0_r in C0. rewrite Z.add_0_r in Z0.
    unfold HEAD, MEM in Hmode.
    pose proof (is6p_mode_h _ _ _ _ Msc) as C8. pose proof (is6p_hold_h _ _ _ _ Msc) as C80. pose proof (is6p_bits_h _ _ _ _ Msc) as C88.
    assert (P2 : getr (cv_R0 v) 2 = zw (cv_sp v - 224 + 224)) by (rewrite G2; f_equal; lia).
    pose proof (s_entryM_fields s) as (Eh & Eb & Ew & Ewb & Ewbits & Ews).
    assert (Hput : 0 <= ic_next_out c <= cv_NO v) by (clear - Hno CP0; lia).
    (* [comment removed for export] *)
    destruct (Z.eqb_spec (is_mode s) TYPE) as [ET|NT]; [clear L1E0 | exfalso; exact (NT L1E0)].
    - (* [comment removed for export] *)
      hide_disj_infl6p. l1sx_armP pro_pins ilP 80%nat [true; true; true; true; true; true; true; false; false] pro_rds
        (@nil (Z * expr)) [(45%nat, 16211); (46%nat, 2 ^ 64); (47%nat, 2 ^ 64)] v
        (mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (ic_avail_in c + IPAD) (ic_avail_out c) Z_OK)
        [is_mode s; cv_fa v; cv_ff v] NoVals F0
        (mkst (cv_R0 v) (Z_to_bv 64 pc6p_inflate) M s6p_rom) R1 HR1 Hfr1 Hms1.
        5: l1sx_cut_sok.
        22-35: l1sx_go.
        8-21: l1sx_go.
        5-7: l1sx_go.
        4: l1sx_ob_fb.
        3: l1sx_ob_vb.
        2: l1sx_ob_pins.
        1: l1sx_ob_sc.
      all: unhide_disj_infl6p.
      all: cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret].
      all: try arm_side.
      all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "LEFTP1" G end.
      lazymatch type of Hms1 with msteps _ _ (mkst _ _ ?Mx _) =>
        lazymatch Mx with context [wbytes ?Mm (zw (cv_S v + 8)) ?bsm] =>
          assert (A1 : agree_out [(cv_sp v - INF_FRAME, INF_FRAME)] M Mm) by (unfold INF_FRAME; agree_tower);
          assert (Gr1 : forall x, M x <> None -> Mm x <> None) by grows_tower;
          pose proof (CMEM_mode _ c Mm TYPEDO (CMEM_agree_frame s c M Mm HM0 Hput A1 Gr1) Hput) as HMb;
          change (Z_to_le_bytes 4 TYPEDO) with bsm in HMb;
          assert (A2 : agree_out [(cv_sp v - INF_FRAME, INF_FRAME)] (wbytes Mm (zw (cv_S v + 8)) bsm) Mx) by (unfold INF_FRAME; agree_tower);
          assert (Gr2 : forall x, wbytes Mm (zw (cv_S v + 8)) bsm x <> None -> Mx x <> None) by grows_tower;
          pose proof (CMEM_agree_frame _ c _ Mx HMb Hput A2 Gr2) as HM1;
          set (M1 := Mx) in *
        end
      end.
      symex_reg HR1 (12%bv : reg) as Q12.
      destruct (disp_run TYPEDO ltac:(unfold HEAD, TYPEDO, MEM; lia) R1 M1 (cm_rod _ _ _ HM1) Q12
                  ltac:(symex_reg HR1 (31%bv : reg) as Q; exact Q)
                  ltac:(symex_reg HR1 (29%bv : reg) as Q; exact Q) ltac:(symex_reg HR1 (25%bv : reg) as Q; exact Q))
        as (R2 & Hms2 & Q9 & Hfr2).
      exists R2, M1.
      assert (Em : is_mode (s_entryM s) = TYPEDO) by (unfold s_entryM; rewrite (proj2 (Z.eqb_eq _ _) ET); destruct s; reflexivity).
      rewrite Em.
      split; [eapply msteps_trans; [| exact Hms2]; subst M1; by_run Hms1|].
      assert (Es : s_entryM s = iset_mode s TYPEDO) by (unfold s_entryM; rewrite (proj2 (Z.eqb_eq _ _) ET); reflexivity).
      split.
      { unfold W1Mp, W1M. rewrite Es. apply (LMEM_of_CMEM _ c _ M1 HM1); [| | reflexivity]; subst M1.
        - rewrite ?szwrap32_small by (clear - Cflush; lia). rewrite Hai. clear - CS Csp CfS. unfold sep in CfS. ifr_head.
          25: ifr_cell. 24: ifr_cell. 23: ifr_cell. 22: ifr_cell. 21: ifr_cell. 20: ifr_cell. 19: ifr_cell.
          18: ifr_cell. 17: ifr_cell. 16: ifr_cell. 15: ifr_cell. 14: ifr_cell. 13: ifr_cell.
          12: ifr_cell. 11: ifr_cell. 10: ifr_cell. 9: ifr_cell. 8: ifr_cell. 7: ifr_cell.
          6: ifr_cell. 5: ifr_cell. 4: ifr_cell. 3: ifr_cell. 2: ifr_cell. 1: ifr_cell.
        - cbn [ir_out]. rewrite Hao. unfold INF_FRAME. clear - CS Csp CfS CP0. unfold sep in CfS. tower_cell. }
      split. { unfold RETC, W1Mp, W1M, INF_FRAME. cbn [w_r ir_ret]. subst M1. unfold Z_OK. tower_cell. }
      split.
      { unfold LFIX, INF_FRAME, A6P_JTAB. repeat match goal with |- _ /\ _ => split end;
          (lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr2 n eq_refl) end;
           first [ lazymatch goal with |- getr _ ?n = _ => symex_reg HR1 n as Q; rewrite Q; first [reflexivity | f_equal; lia] end
                 | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr1 n eq_refl); first [assumption | reflexivity] end
                 | match goal with |- ?G => idtac "LFIX LEFT" G end ]). }
      split.
      { unfold LVARS, W1Mp, W1M. cbn [w_r ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next]. rewrite Eh, Eb.
        repeat match goal with |- _ /\ _ => split end;
          (lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr2 n eq_refl) end;
           first [ lazymatch goal with |- getr _ ?n = _ => symex_reg HR1 n as Q; rewrite Q; first [reflexivity | f_equal; lia] end
                 | match goal with |- ?G => idtac "LVARS LEFT" G end ]). }
      split; [exact Q9|].
      split; [subst M1; unfold INF_FRAME; agree_tower | subst M1; grows_tower].
  Qed.
  (*      (      ,          block): pro_run's Qed split; this lemma is its is_mode s <> TYPE case (statement = pro_run's
     premises plus that fact, L1E0); the proof is pro_run's text for that case *)
  Lemma pro_run_N : forall s (c : icall) M,
    CMEM s c M ->
    HEAD <= is_mode s <= MEM -> 0 <= is_bits s < 64 -> 0 <= is_hold s < 2 ^ 64 ->
    ic_avail_in c = cv_NI v - IPAD -> ic_avail_out c = cv_NO v -> ic_next_in c = IPAD -> ic_next_out c = 0 ->
    0 < cv_fa v -> 0 < cv_ff v ->
    getr (cv_R0 v) 2 = zw (cv_sp v) -> getr (cv_R0 v) 10 = zw (cv_ZP v) -> getr (cv_R0 v) 11 = zw (cv_flush v) ->
    is_mode s <> TYPE ->
    let s1 := s_entryM s in
    let w1 := W1Mp s c in
    exists R1 M1,
      msteps DPImg.psegs (mkst (cv_R0 v) (Z_to_bv 64 pc6p_inflate) M s6p_rom) (mkst R1 (Z_to_bv 64 (arm6p_pc (is_mode s1))) M1 s6p_rom)
      /\ LMEM v w1 M1 /\ RETC v w1 M1 /\ LFIX v R1 /\ LVARS v w1 R1 /\ getr R1 9 = zw (-3)
      /\ agree_out [(cv_sp v - INF_FRAME, INF_FRAME); (cv_S v + 8, 4)] M M1
      /\ (forall x, M x <> None -> M1 x <> None).
  Proof.
    intros s c M HM Hmode Hbits Hhold Hai Hao Hni Hno HFA HFF G2 G10 G11 L1E0. match type of L1E0 with ?T => change (l1_hide T) in L1E0 end. cbv zeta.
    open_ictx C. pose proof HM as HM0. open_cmem HM. open_zs Mzs. unfold mapped in *.
    pose proof (is6p_strm_h _ _ _ _ Msc) as C0. cbn [q_strm] in C0. rewrite Z.add_0_r in C0. rewrite Z.add_0_r in Z0.
    unfold HEAD, MEM in Hmode.
    pose proof (is6p_mode_h _ _ _ _ Msc) as C8. pose proof (is6p_hold_h _ _ _ _ Msc) as C80. pose proof (is6p_bits_h _ _ _ _ Msc) as C88.
    assert (P2 : getr (cv_R0 v) 2 = zw (cv_sp v - 224 + 224)) by (rewrite G2; f_equal; lia).
    pose proof (s_entryM_fields s) as (Eh & Eb & Ew & Ewb & Ewbits & Ews).
    assert (Hput : 0 <= ic_next_out c <= cv_NO v) by (clear - Hno CP0; lia).
    (* [comment removed for export] *)
    destruct (Z.eqb_spec (is_mode s) TYPE) as [ET|NT]; [exfalso; exact (L1E0 ET) | clear L1E0].
    - (* [comment removed for export] *)
      hide_disj_infl6p. l1sx_armP pro_pins ilP 80%nat [true; true; true; true; true; true; true; false; true] pro_rds
        (@nil (Z * expr)) [(45%nat, 16211); (46%nat, 2 ^ 64); (47%nat, 2 ^ 64)] v
        (mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (ic_avail_in c + IPAD) (ic_avail_out c) Z_OK)
        [is_mode s; cv_fa v; cv_ff v] NoVals F0
        (mkst (cv_R0 v) (Z_to_bv 64 pc6p_inflate) M s6p_rom) R1 HR1 Hfr1 Hms1.
        5: l1sx_cut_sok.
        22-34: l1sx_go.
        9-21: l1sx_go.
        5-8: l1sx_go.
        4: l1sx_ob_fb.
        3: l1sx_ob_vb.
        2: l1sx_ob_pins.
        1: l1sx_ob_sc.
      all: unhide_disj_infl6p.
      all: cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret].
      all: try arm_side.
      all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "LEFTP2" G end.
      lazymatch type of Hms1 with msteps _ _ (mkst _ _ ?Mx _) =>
        assert (A1 : agree_out [(cv_sp v - INF_FRAME, INF_FRAME)] M Mx) by (unfold INF_FRAME; agree_tower);
        assert (Gr1 : forall x, M x <> None -> Mx x <> None) by grows_tower;
        pose proof (CMEM_agree_frame s c M Mx HM0 Hput A1 Gr1) as HM1;
        set (M1 := Mx) in *
      end.
      symex_reg HR1 (12%bv : reg) as Q12.
      destruct (disp_run (is_mode s) ltac:(unfold HEAD, MEM; lia) R1 M1 (cm_rod _ _ _ HM1) Q12
                  ltac:(symex_reg HR1 (31%bv : reg) as Q; exact Q)
                  ltac:(symex_reg HR1 (29%bv : reg) as Q; exact Q) ltac:(symex_reg HR1 (25%bv : reg) as Q; exact Q))
        as (R2 & Hms2 & Q9 & Hfr2).
      exists R2, M1.
      assert (Es : s_entryM s = s) by (unfold s_entryM; rewrite (proj2 (Z.eqb_neq _ _) NT); reflexivity).
      rewrite Es.
      split; [eapply msteps_trans; [| exact Hms2]; subst M1; by_run Hms1|].
      split.
      { unfold W1Mp, W1M. rewrite Es. apply (LMEM_of_CMEM _ c _ M1 HM1); [| | reflexivity]; subst M1.
        - rewrite ?szwrap32_small by (clear - Cflush; lia). rewrite Hai. clear - CS Csp CfS. unfold sep in CfS. ifr_head.
          25: ifr_cell. 24: ifr_cell. 23: ifr_cell. 22: ifr_cell. 21: ifr_cell. 20: ifr_cell. 19: ifr_cell.
          18: ifr_cell. 17: ifr_cell. 16: ifr_cell. 15: ifr_cell. 14: ifr_cell. 13: ifr_cell.
          12: ifr_cell. 11: ifr_cell. 10: ifr_cell. 9: ifr_cell. 8: ifr_cell. 7: ifr_cell.
          6: ifr_cell. 5: ifr_cell. 4: ifr_cell. 3: ifr_cell. 2: ifr_cell. 1: ifr_cell.
        - cbn [ir_out]. rewrite Hao. unfold INF_FRAME. clear - CS Csp CfS CP0. unfold sep in CfS. tower_cell. }
      split. { unfold RETC, W1Mp, W1M, INF_FRAME. cbn [w_r ir_ret]. subst M1. unfold Z_OK. tower_cell. }
      split.
      { unfold LFIX, INF_FRAME, A6P_JTAB. repeat match goal with |- _ /\ _ => split end;
          (lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr2 n eq_refl) end;
           first [ lazymatch goal with |- getr _ ?n = _ => symex_reg HR1 n as Q; rewrite Q; first [reflexivity | f_equal; lia] end
                 | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr1 n eq_refl); first [assumption | reflexivity] end
                 | match goal with |- ?G => idtac "LFIX LEFT" G end ]). }
      split.
      { unfold LVARS, W1Mp, W1M. cbn [w_r ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next]. rewrite Es.
        repeat match goal with |- _ /\ _ => split end;
          (lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr2 n eq_refl) end;
           first [ lazymatch goal with |- getr _ ?n = _ => symex_reg HR1 n as Q; rewrite Q; first [reflexivity | f_equal; lia] end
                 | match goal with |- ?G => idtac "LVARS LEFT" G end ]). }
      split; [exact Q9|].
      split; [subst M1; unfold INF_FRAME | subst M1; grows_tower].
      (* [comment removed for export] *)
      (*      (      ): agree_tower in two sentences (agree_step = one level of it), the weakening side first *)
      apply (agree_out_weaken [(cv_sp v - INF_FRAME, INF_FRAME)]).
      2: intros x Hx; cbn [in_franges] in Hx |- *; tauto.
      1: do 8 agree_step.
      all: agree_tower.
  Qed.
  Lemma pro_run : forall s (c : icall) M,
    CMEM s c M ->
    HEAD <= is_mode s <= MEM -> 0 <= is_bits s < 64 -> 0 <= is_hold s < 2 ^ 64 ->
    ic_avail_in c = cv_NI v - IPAD -> ic_avail_out c = cv_NO v -> ic_next_in c = IPAD -> ic_next_out c = 0 ->
    0 < cv_fa v -> 0 < cv_ff v ->
    getr (cv_R0 v) 2 = zw (cv_sp v) -> getr (cv_R0 v) 10 = zw (cv_ZP v) -> getr (cv_R0 v) 11 = zw (cv_flush v) ->
    let s1 := s_entryM s in
    let w1 := W1Mp s c in
    exists R1 M1,
      msteps DPImg.psegs (mkst (cv_R0 v) (Z_to_bv 64 pc6p_inflate) M s6p_rom) (mkst R1 (Z_to_bv 64 (arm6p_pc (is_mode s1))) M1 s6p_rom)
      /\ LMEM v w1 M1 /\ RETC v w1 M1 /\ LFIX v R1 /\ LVARS v w1 R1 /\ getr R1 9 = zw (-3)
      /\ agree_out [(cv_sp v - INF_FRAME, INF_FRAME); (cv_S v + 8, 4)] M M1
      /\ (forall x, M x <> None -> M1 x <> None).
  Proof.
    intros s c M HM Hmode Hbits Hhold Hai Hao Hni Hno HFA HFF G2 G10 G11.
    destruct (Z.eq_dec (is_mode s) TYPE) as [ET|NT];
      [exact (pro_run_T s c M HM Hmode Hbits Hhold Hai Hao Hni Hno HFA HFF G2 G10 G11 ET) | exact (pro_run_N s c M HM Hmode Hbits Hhold Hai Hao Hni Hno HFA HFF G2 G10 G11 NT)].
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
  Lemma iframe6p_slots : forall M, iframe6p v M ->
    cell DPImg.psegs M (cv_sp v - 224 + 216) 8 (bv_unsigned (getr (cv_R0 v) 1))
    /\ cell DPImg.psegs M (cv_sp v - 224 + 208) 8 (bv_unsigned (getr (cv_R0 v) 8))
    /\ cell DPImg.psegs M (cv_sp v - 224 + 200) 8 (bv_unsigned (getr (cv_R0 v) 9))
    /\ cell DPImg.psegs M (cv_sp v - 224 + 192) 8 (bv_unsigned (getr (cv_R0 v) 18))
    /\ cell DPImg.psegs M (cv_sp v - 224 + 184) 8 (bv_unsigned (getr (cv_R0 v) 19))
    /\ cell DPImg.psegs M (cv_sp v - 224 + 176) 8 (bv_unsigned (getr (cv_R0 v) 20))
    /\ cell DPImg.psegs M (cv_sp v - 224 + 168) 8 (bv_unsigned (getr (cv_R0 v) 21))
    /\ cell DPImg.psegs M (cv_sp v - 224 + 160) 8 (bv_unsigned (getr (cv_R0 v) 22))
    /\ cell DPImg.psegs M (cv_sp v - 224 + 152) 8 (bv_unsigned (getr (cv_R0 v) 23))
    /\ cell DPImg.psegs M (cv_sp v - 224 + 144) 8 (bv_unsigned (getr (cv_R0 v) 24))
    /\ cell DPImg.psegs M (cv_sp v - 224 + 136) 8 (bv_unsigned (getr (cv_R0 v) 25))
    /\ cell DPImg.psegs M (cv_sp v - 224 + 128) 8 (bv_unsigned (getr (cv_R0 v) 26))
    /\ cell DPImg.psegs M (cv_sp v - 224 + 120) 8 (bv_unsigned (getr (cv_R0 v) 27)).
  Proof.
    intros M HF. unfold iframe6p, INF_FRAME in HF. destruct HF as [Fsv _].
    repeat match goal with |- _ /\ _ => split end;
      lazymatch goal with |- cell _ _ (_ + ?o) 8 (bv_unsigned (getr _ ?r)) =>
        let X := fresh in let k := eval vm_compute in (bv_unsigned r) in
        pose proof (Fsv k o) as X;
        replace (Z_to_bv 5 k : reg) with r in X by (apply bv_eq; reflexivity);
        apply X; cbn; tauto
      end.
  Qed.

  (* [comment removed for export] *)
  Definition epi_rds : list (option expr) :=
    [RVal (EVar 33%nat); RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat);
     RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (EVar 45%nat)].
  Lemma epi_run : forall R M (rc : Z),
    iframe6p v M -> getr R 2 = zw (cv_sp v - INF_FRAME) -> getr R 21 = zw rc ->
    exists R',
      msteps DPImg.psegs (mkst R (Z_to_bv 64 pc6p_ret) M s6p_rom) (mkst R' (getr (cv_R0 v) 1) M s6p_rom)
      /\ getr R' 10 = zw rc /\ getr R' 2 = zw (cv_sp v)
      /\ (forall r : reg, In r [1; 9; 18; 19; 20; 21; 22; 23; 24; 25; 8; 27; 26]%bv -> getr R' r = getr (cv_R0 v) r)
      /\ getr R' 3 = getr R 3 /\ getr R' 4 = getr R 4.
  Proof.
    ltac2:(KReplay.run1z (kr_t_Infl6p ()) [] "#/&gp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=Q1<g003LS1>Q!ss&8!sP%?O1pB1!td%3nS1@g004Lp,1vf1O2g005\S1A!sf%66S1Bf3g0078S1CQ!tm$7[S1D!t[/Eg0089S1Fg008US1GQ15Q1EO2dO3S1H!s{$98S1Ig00:=S1Jg00:ZS1Kp,1vO1g00;gS1LO2S1MO1O3Q!tM$Q1Bf4Q!tC$Q1DQ11!tA$!vC$NO1S1OO1S1PQ1FQ!t?&P!t?&QO2Q1If2O1O3g00=8p,1vp,1C!tW$>FQ1Bg00?GS1R!tO%!t3-3O1!sx-!s7%!s}&SO2S1T!t}$@T!sy0AaS1Ug00B<S1Vg00BXS1WQ1Wg00C5Q1L!sK$DFS1XO2Q!ul'O2Q!s[$EYS1YQ!v&-F5S1ZQ1E!uk'!s%/!w7&[O1S1\O1S1]O1S1^O1S1_O2S1`O2!v[$@g00FRS1a!t#+!st$9O1S1bO2S1cg00G2S1!uP$eO2S1f!tt$GP!uP,Q1UQ1YQ1dg00H]S1g!u/-!s?$WQ!s:'Q!y#&!s%+[O1!s$%S1hO1S1iO2Q!tl,Q1a!sa1!{0$jO2S1kQ1dO3O2!t\$Ij!t\9K6S1l!t\6l!t\71!s/'!tW$m!tg'!tk%nO2S1o!ti3!sn+!vJ$p!ta/LB!ta9MOS1q!ta6q!xF+N\S1r!sH,`!sM&V!t|$!~-$sQ!sG/Y!s4+Q!x~,!x^$tO2S1uO2!s$%g00Oi!tc9Q6S!s=$!tc3v!tc+RCS1w!tc8dQ!s?/Y!s4+Q!tH0S!yF3V!tH%T]S1x!se'S1y!tK-x!tK+UjS1z!tK0g00W7S1{!sU$!wU%!sG&!wJ$!s:'x!s:-!tF&!uk&Q!sw/V!sd-!|`24O1S1|O1S1}O1S1~O2S20O2!v]-!t4+!y00!tH+bO2S2!tP'!v/-WQ!v/9XaS22!ti/!s4'!zk'!~<+23O1!ss&Z1!ss9[@S24!wc/!s4'!u^-:O1S25O2S26!st&\O!st2!sw,]_S27!sw0!s4&Q!sd%!sU2^lS28!sU08!sU5!sR&`9S29!sR09!sR0!tk&aGp!#6Q-bXS2:g00c4!s=0dBS2;!#3A,i!s<$e!zC/2;!}v-n!sF$f^!uo/!xK%!|w+S2<!sZ$!}_&!s@-!#;l'gl!sf5!|&+S2=!sf$!|b&!s@-!sf+i:!tn2!y\+!zk+g00jH!ua0kWS2>Q1JQ1MQ1XO2S2?!|M$L!s4&@!u}04g00lY!t5/>Q2?Q2@!v'04g00mh!sL/<!sO-!ux44!u8+o7!s[/=!s[-!um4!s[+10F!t^8!us44g011U!sR1!uR-!u8312d!sR>!u;5g0143!sX>!u85g015B!sX>!u886!~W/!vv%!u/-!v|?17`p!v|3!sa0!w&>8o!tv2!s^/!tv8:>!sX2!tg3!v0:;Mp!uV4!sa5!tA5!ty+<\p!u\4!t83!sg@=k!sg-1V!#@i,!#8'-}!#6C$AO2S2BO2g01?:!s^2oQ2?!s@$@KfUfSO2Q1Ug01AnS2Cg01C1S2DfU!||$J!#Aw0mO1S2EO2S2F!#?K31Q23O1S2GO1S2HO1S2I!#?L%2JO2S2Kg01D9S2LQ!s%7g01DXS2M!sW%NO1S2OO1S2PO1S2QO1S2RO1S2SO1S2Tg01E7S2UQ1;Q1TO2S2VO5Q1UQ2CQ!u1'!tp32Q!th%W!#A3'2XO2S2YQ2TQ!sq&BQ!#G92j!#G4,j!#G/$2ZO2O2S2[!tAD1!tD$!v3$\O1S2]!tI,^O2S2_!tI@!x=%7O1S2`O1S2a!tY,2a!tY&b!tY%c!utG!tQ$d!tQ,eO2S2f!tQC2Q!tL%gO1S2h!tQ-h!tQ&i!tQ%j!tQD}!tI,kO2S2l!utE!tI%!z3$n!tI-n!tI&o!tI%p!utF1|O1S2q!tQ,rO2S2s!utE1!zI$tO1S2u!tQ-u!tQ&v!tQ%w!tQDO!tI,xO2S2y!tI:Q!sw%z!swC2t!sw,{O2S2|!uBB2qO1S2}!u:-}!u:&~!tA$30!tAD!#JZ'S31O2S32!tA@~!|I-~!t9%33!t9%4!t9Dg!t7'5O1S36O2S37!uWCdO1S38!tD,38!tD&9!tD%:!}gG8!uZ'O1S3;O2S3<!tFC]O1S3=!tF-=!tF&>!tF%?!tF>:O1S3@O1S3AO2S3B!t:CWO1S3C!t:-C!t:&D!t:%EO5!uW?\!uR,FO2S3G!t>CHO1S3H!t>-H!t>&I!t>%JO5!#FC&!s$3!uj,VQ2K!|xC!#Vw$O3S3KO2S3LO2S3M!vW/VQ!#7QEO3S3NO2S3OO2S3P!sf2!#6n?2a!sf&QO2S3RO2S3S!sf2!#6'?2h!sf&TO2S3UO2S3V!sf2!#5H?2n!sf&WO2S3XO2S3Y!sf2!#4]?2u!sf&ZO2S3[O2S3\!sf2y!v^@P!sf&]O2S3^O2S3_!sf2!#3i?2}!sf&`O2S3aO2S3b!sf1!#36EO3S3cO2S3dO2S3e!sf2!~`@!~X$O3S3fO2S3gO2S3h!sf2!~$@!}x$O3S3iO2S3jO2S3k!sf2!}T@!}L$O3S3lO2S3mO2S3n!}C+VQ!|yA!|q$O3S3oO2S3pO2S3q!|h;g01EaS3rQ1=!s%$Ug01F;S3sQ2Dg01G?S3tp,2fxfYg01HAQ1;g01HgS3uO2S3vfXg01J7S3wO5Q!sQ'0Q3LfXQ3wO5O3Q!#V|%<Q1Bf0!}[-NO1S3x!ty&yO2S3zQ1IfW!#c;$!s[7E!sS&{O2Q1I!#a3+1S3|O3S3}!s]$6Q15O1S3~g01KCQ3~f0g01KZS40Q3~Q3KQ!s/&Q!s/'T!s/'W!s/'Z!s/']!s/'`!s/'c!s/'f!s/'i!s/'N!s/'o!s/'lg01L:S41Q3~O1S42O3!s$=S4!#f',2f1O2S44!xN/!s9%5O3!#I<$i201rpB1120S46!w-<!#XZ&!v[%47O2S48Q1BfYQ47O2!#gH-!s]+s!sS&9O2S4:!sS&9O2!#Z>-i212R'pB0121O2f0!z\&X!#7F%!#6o0Y!#6o%!#6E0Y!#6E%!#5s0Y!#5s%!#5I0Y!#5I%!#4w0Y!#4w%!#4M0Y!#4M%!#3{0Y!#3{%!#3Q0Y!#3Q%!#3#0Y!#3#%!~U1Y!~U&!~'1Y!~'&!}Y-Y!}Y&!}/=!se,Z!v98Z!v98Z!v98Z!v98Z!v98Z!v98Z!v98Z!v98Z!v98Z!v98Z!v95Z!v9BQ!#4;,Q3sQ2D!#3^']Q3vf\Q!#3r4\!#3r3!#3R$[!#3R&!~y%!|3/!{i%]!{i1!{Q%]!{Q4!{K4\!wz8]!wz8]!wz8]!wz8]!wz8]!wz8]!wz8]!wz8]!wz8]!wz8]!wz5]!wzC!sc+^!uy8^!uy8^!uy8^!uy8^!uy8^!uy8^!uy8^!uy8^!uy8^!uy5^!uy@!zs>aQ3vf`!zs6`!zs:_!zsCa!zs7a!zsE`!wb8a!wb8a!wb8a!wb8a!wb8a!wb8a!wb8a!wb8a!wb8a!wb5a!wbA!sa+b!ua8b!ua8b!ua8b!ua8b!ua8b!ua8b!ua8b!ua8b!ua5b!ua>!zC>eQ3vfd!zC6d!zC:c!zCCe!zC7e!zCEd!wJ8e!wJ8e!wJ8e!wJ8e!wJ8e!wJ8e!wJ8e!wJ8e!wJ5e!wJ?!s_+f!uI8f!uI8f!uI8f!uI8f!uI8f!uI8f!uI8f!uI5f!uI<!yk>iQ3vfh!yk6h!yk:g!ykCi!yk7i!ykEh!w28i!w28i!w28i!w28i!w28i!w28i!w28i!w25i!w2=!s]+j!u18j!u18j!u18j!u18j!u18j!u18j!u15j!u1:!y;>mQ3vfl!y;6l!y;:k!y;Cm!y;7m!y;El!vr8m!vr8m!vr8m!vr8m!vr8m!vr8m!vr5m!vr;!s[+n!tq8n!tq8n!tq8n!tq8n!tq8n!tq5n!tq8!xc>qQ3vfp!xc6p!xc:o!xcCq!xc7q!xcEp!vZ8q!vZ8q!vZ8q!vZ8q!vZ8q!vZ5q!vZ9!sY+r!tY8r!tY8r!tY8r!tY8r!tY5r!tY6!x3>uQ3vft!x36t!x3:s!x3Cu!x37u!x3Et!vB8u!vB8u!vB8u!vB8u!vB5u!vB7!sW+v!tA8v!tA8v!tA8v!tA5v!tA4!w[>yQ3vfx!w[6x!w[:w!w[Cy!w[7y!w[Ex!v&8y!v&8y!v&8y!v&5y!v&5!sU+z!t%8z!t%8z!t%5z!t%2!w'>}Q3vf|!w'6|!w':{!w'C}!w'7}!w'E|!uj8}!uj8}!uj5}!uj3!sS+~!si8~!si5~!si0!vS=p+01BQ3vp+01A!vY5!s=,!v\4p+01@!v_B!t+%!vb5!s>&!veB!tK&!ug5!u'&!uj2!s<&!um/!sW/C!sW8C!sW-!vDAF!vD&E!vD9E!vD=D!vDFF!vD:F!vDHE!uR8F!uR0~g01LZ!#hf/0O2S4;O1!sy$0Q3~!tg$VQ1d!#nc%4;O2S4<O2Q1YQ4<!$?T%!#i2$f0Q1SO1!sY-V!sN%2V!sN&f1Q2Z!sH0[!sH&[!sH'2Q2b!sH0c!sH&c!sH'3Q2i!sH0j!sH&j!sH'4Q2o!sH0p!sH&p!sH'5Q2v!sH0w!sH&w!sH'6Q1Q!sH0z!sH&z!sH'7Q2~!sH/30!sH%30!sH'8Q33!sH04!sH&4!sH'9Q39!sH0:!sH&:!sH':Q3>!sH0?!sH&?!sH';Q3D!sH0E!sH&E!sH'<Q3I!sH0J!sH&J!sH&g01MaS4=Q1<!z`&TO1!s3$!z:$!z7%WQ3]O2f0O3i221b!y9$2p+01QQ1IQ1a!s]$!sw%1S4>g01N?S4?!st&O6!ss0VQ1QO2Q4>O3g01OHS4@g01OiS4Ag01Q2S4B!zr&Vg01R9S4C!tR$g01S>S4DQ1@Q40Q1@Q2F!s/&3M!s/'P!s/'S!s/'V!s/'Y!s/'\!s/'_!s/'b!s/'e!s/'h!s/'k!s/'n!s/'q!s/&!um%U!um$Q41Q!#5W$S4E!#r~>g01S[S4F!s0$TcS4Gg01UgS4HO4S4IO3S4Jg01VlS4Kg01X5S4!$:}8!s%XTO1S4MO1S4NO1S4OO1S4PO1S4QO1S4RO1S4SO1S4!sN$UO1S4VO1S4WO1S4XO1S4YO1S4ZO1S4[O1S4\O1S4]O1S4^O1S4_O1S4`O1S4aO1S4bO1S4cO1S4dO1S4eQ2JQ2TQ!uG%!s:%fO1S4gO4S4!w7$4AQ4KQ4eQ2X!sP-!sK$iO1S4jO4S4k!sP1^!sP-!sK$lO1S4mO4S4n!sP1e!sP-!sK$oO1S4pO4S4q!sP1k!sP-!sK$rO1S4sO4S4t!sP1r!sP-!sK$uO1S4vO4S4w!sP1x!sP-!sK$xO1S4yO4S4z!sP1{!sP-!sK${O1S4|O4S4}!sP031!sP-!sK$~O1S50O4S51!sP16!sP-!sK$2O1S53O4S54!sP1;!sP,!sK%5O1S56O4S57!sP1A!sP-!sK$8O1S59O4S5:!sP1F!sP-!sK$;O1S5<O4S5=!sP%g01Y>Q4gO1S5>Q41Q4A!|\$5?O3S5@O3S5AO3S5BO3S5CO3S5DO3S5EO3S5FO3S5GO3S5HO3S5IO3S5JO3S5Kg01ZGS5L!#3V&!#zu'Q3MflQ4=!#3C%1@Q1A!s2%!#5;$31zpB0123g01[RS5M!$WO15NQ1y!#6Q%!s7%O!#8{&!$Q^'!s+%S5PQ5M!$Fs,!sT$Q!sb'!$cB+!sh+1c!sh3Rg01\CS5SQ1EQ1_O2S5T!$S=&EO2S5!#8+&1_O!$SV'`!sl3V!sK'!sY$WQ2:g01\kS5X!s}%f1O3pB0000i242Ha!uw$4S5YQ!sS$!sd'!s~/!sF$ZQ!tg%2AO2S5[Q!t\+2A!t\+2B!t\3\!s|&!tL%2A!tL,!tF']!tF0!sh0!sF$^!tF&1~O2S5_!tF,1~!tF,0!tF3`!tF01~!tF5a!tF10!tF3b!uf'5O2S5c!uf-5!tF,6!tF3d!uf15!tF5e!tF16O2S5f!tI1g!ui'tO2S5h!ui-t!xg,u!tI3i!ui1t!tI5j!xQ1u!ui3kQ5Mp+01a!te&l!sP%!s9$O2Q5f!s`'ap+01!#C5$S5m!tW3n!{p$!$g2/5o!sa'l!{p6p!sh3p!sh$!$V9'jO2S5q!sT'!$jm,!s7%j!s1,k!sp3rQ1@Q41g01]OS5sO1g01^;S5tQ!s3'[Q1@f1O2S5ug01_9S5vQ1@!sB$_WS5wg01`;S5x!s;'`fS5yg01aES5zQ5zg01aeS5{g01bES5|Q1@g01c!#>z$3O2S5}g01cSS5~Q5}O4g01d:S60O7g01dZQ!t$&Q5{O2S61g01e<f0f2g01enS62g01fHS63g01fhS64O2S65Q1AQ!s9$gHf0f2O2Q64O3dg01h4!tG$df1O3O4S66i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x!#J>$8S67!#64'f0f0O3!yB$8S68f0Q3MO1i297__arith!sg$9i2:8__sat233!s8$:i2;!s8'4!s8$;i2<!s8'5!s8$<i2=!s8'6!s8$=i2>!s8'7!s8$>i2?!s8'8!s8$?i2@!s8'9!s8$@i2A!s8&40!s8$Ai2B!s8'1!s8$Bi2C!s8'2!s8$Ci2D!s8'!u&%Di2E!s8'!u&%Ei2F!s8'!u&%Fi2G!s8'!u&%Gi2H!s8'!u&%HQ1aQ3M!$Y`$g01hSS69Q1jg01i0S6:!#C2$6;O2S6<O2S6=O2g01iPS6>Q3MQ6=g01j3S6?!#IR,MO2S6@Q1Y!sH%O2S6AO2Q1UQ!s<+!$Zx$!t9$!|M%6BO2S6CO2S6D!t1$j^S6EQ6@Q6A!s+$Dg01kGS6F!s4$@Q62p-0Q6@O2O3g01kmS6G!xy$!t1$1@f0i2I1x!y=$I!s9%!{`%lRQ1Yf1f0O2O1i2J1y!sJ$J!sP%S6H!#=-$Q62!#<x$O2Q6=Q6Cg01m0S6I!t3'!s%/Z!t?$!t:'!s19Z!sS&!s~$g01mVS6J!td+n9S6KQ1Z!tg&4O2i2K1m!sc$Ki2L1n!s1$LQ1E!vX$!tk$1EO2Q6<Q6BQ!tf869!tfE!sJ$!tf+Q!ta'Q6KQ69!t\,!tW%!tR'jQ1j!tR'!x+$LQ6;!yM%n]g01oBS6M!tV-:Q6:!tN;!w0'6:f0!$j|$!s>$2T!t2$LO<OBOBS6NO<O6Q5NQ5PQ5QQ5RQ5TQ5VQ5YQ5ZQ5[Q5\Q5]Q5^Q5_Q5`Q5aQ5bQ5cQ5dQ5eQ5gQ5hQ5iQ5jQ5kQ5lQ5nQ5oQ5p!#:j%!z?%O!#:j+6B!#:j'6C!#7]16P!#:j/6B!#:j36Q!#:j/!sh0!sF$RQ5qQ!#8M&Q5sO1Q!#8C%Q5uQ!#82+oaS6S!#7'+yQ5z!s%${g020ES6T!sB7Q5w!s=9!#8L$20iS6U!wc$dO2S6Vg021LS6WQ5}O4Q60O7S6X!sk@Q5}g0223S6Yg022ZS6!{F$!s|&EO2S6[Q1;O3S6\!sy+]O7S6^g023=S6_Q5zO1Q6^O8Q61Q6!#4Q$!#4i$!s2%7!vj$8S6`!s{$!w_&f0O2S6aQ1Yf!#X5$S6bO!$tH+f1O2S6c!~B$!sE&d!wB08S6ef0Q3MfOO!#6]$!#7A$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$Hi2M!#6o&!#8a$Mi2N!s8'!tF%NO4O3O6O8Q3rQ5tQ1?O1S6fQ6f!uJ$AQ1>Q6fO1S6gg023_S6h!#Jf%WQ1IQ1Wg024`S6iQ!#WG$XQ!#WB~!#WBVV!#WB26j!#WB>Q4FO3Q4GQ4HO4S6kQ4eO2S6lQ2JO2O1Q2TO4g025eQ6f!x{%m!#c&%@g026GS6nf0O1Q6iQ6kQ4g!#c1$i2O2bs!yh$OO2eQ!#Z|+Q4IQ4hO4eQ4@Q4AQ4JQ4kQ5JQ!#No-!$BA%Q3Pfh!#No&P!uY$!#No$P!#?b$0123!#4SxqQ5rQ67Q!#@g$PO!#>j$!zy~Q1aQ3PQ6=O2Q6>!s1%Q!#=~/PO2S6oQ1Y!sN'S6p!#=~%!s<+CO2S6qO2Q6EQ6oQ6p!s+$qQ6F!s/$o!#=^&oO2O3Q!#=Y2!#8}&YQ6H!wD%!#=,&P!#=,&Q!#8h}6OQ6PQ6QQ!#7T'6`Q!#3D$PfN!#3D~!#3D$!s+$M!s+$!#3+/!~|/6gQ!~o3Q6lQ2X!|:+Q!|-,Q!|%1j!|%%!{{<k!{{1nQ5I!{{0!$CI%Q3Sfd!{{'S!{{-S!{{~!{{6S!{{~!{{/S!{{,S!{{4SO2S6r!{e$!sN%S6s!{{&!s<+!{{$t!{{&rQ6s!s+$t!{{$r!s%$!{{%r!{{FS!sx$!{{%S!{{~!{{GSfM!{{~!{{f^!{{Fm!{{Bn!{{1qQ5H!{{0!$E%%Q3Vf`!{{'V!{{-V!{{~!{{6V!{{~!{{/V!{{,V!{{4VO2S6u!{e$!sN%S6v!{{&!s<+!{{$w!{{&uQ6v!s+$w!{{$u!s%$!{{%u!{{FV!sx$!{{%V!{{~!{{GVfL!{{~!{{fe!{{Fp!{{Bq!{{1tQ5G!{{0!$G9%Q3Yf\!{{'Y!{{-Y!{{~!{{6Y!{{~!{{/Y!{{,Y!{{4YO2S6x!{e$!sN%S6y!{{&!s<+!{{$z!{{&xQ6y!s+$z!{{$x!s%$!{{%x!{{F!sx%!{{%Y!{{~!{{GYfK!{{~!{{fk!{{Fs!{{Bt!{{1wQ5F!{{0!$Iy%Q3\fX!{{'\!{{-\!{{~!{{6\!{{~!{{/\!{{,\!{{4\O2S6{!{e$!sN%S6|!{{&!s<+!{{$}!{{&{Q6|!s+$}!{{${!s%$!{{%{!{{F\!sx$!{{%\!{{~!{{G\fJ!{{~!{{fr!{{Fv!{{Bw!{{1zQ5E!{{0!$M9%Q3_fT!{{'_!{{-_!{{~!{{6_!{{~!{{/_!{{,_!{{4_O2S6~!{e$!sN%S70!{{&!s<+CO2S71!{{&~Q70!s+$1!{{$~!s%$!{{%~!{{F_!sx$!{{%_!{{~!{{G_fI!{{~!{{fx!{{Fy!{{Bz!{{1}Q5D!{{0!$Q%%Q3bfP!{{'b!{{-b!{{~!{{6b!{{~!{{/b!{{,b!{{4bO2S7!$>C$!sN%S7!%a&%!s<,!{{$4!{{%72Q73!s+$4Q6F!s/$2!{{&72!{{Fb!sx$!{{%b!{{~!{{GbfH!{{~!{{f{!{{F|!{{B}!{{051Q5C!{{/!$UI&Q3efL!{{'e!{{-e!{{~!{{6e!{{~!{{/e!{{,e!{{4eO2S75!{e$!sN%S76!{{&!s<+!{{$7!{{&5Q76!s+$7!{{$5Q75!{{'5!{{Fe!sx$!{{%e!{{~!{{GefG!{{~!{{e31!{{E50!{{A51!{{14Q5B!{{0!$ZA%Q3hfH!{{'h!{{-h!{{~!{{6h!{{~!{{/h!{{,h!{{4hO2S78!{e$!sN%S79!{{&!s<+!{{$:!{{&8Q79!s+$:!{{$8Q78!{{'8!{{Fh!sx$!{{%h!{{~!{{GhfF!{{~!{{f6!{{F3!{{B4!{{17Q5A!{{0!$_T%Q3kfD!{{'k!{{-k!{{~!{{6k!{{~!{{/k!{{,k!{{4kO2S7;!{e$!sN%S7<!{{&!s<+!{{$=!{{&;Q7<!s+$=!{{$;Q7;!{{';!{{Fk!sx$!{{%k!{{~!{{GkfE!{{~!{{f;!{{F6!{{B7!{{1:Q5@!{{0!$e3%Q3nf@!{{'n!{{-n!{{~!{{6n!{{~!{{/n!{{,n!{{4nO2S7>!{e$!sN%S7?!{{&!s<+!{{$@!{{&>Q7?!s+$@!{{$>Q7>!{{'>!{{Fn!sx$!{{%n!{{~!{{GnfD!{{~!{{fA!{{F9!{{B:!{{1=Q5?!{{0!$mr%Q3qf?!{{'q!{{-q!{{~!{{6q!{{~!{{/q!{{,q!{{4qO2S7A!{e$!sN%S7B!{{&!s<+!{{$C!{{&AQ7B!s+$C!{{$AQ7A!{{'A!{{Fq!sx$!{{%q!{{~!{{GqfC!{{~!{{fF!{{F<!{{B=!{{1!$c>'g027D!$xY%QO!&:L$<Q1Ig028OQ6iQ4IQ4gO2S7Dg028mQ1!&I1&!tc$1IQ7DO1O3!t?4>O4eg029K!tA%O2O6!s$=g029lS7E!sh/!$el%hQ5KO3S7FO4eQ!sH/!$px$!$@W82!$@<&2[!s/'c!s/'j!s/'p!s/'w!s/'z!$@&&0!s/'4!s/':!s/'?!s/'E!s/'JQ!$pV@!$@:/Q7FO4g02;4!uT$!vR'WQ6kO3!uj&5>!s/'!$h@%Q!$hs'!$iN'!$j%'!$j\+!$k7'!$kj'!$lE'!$lx'!$mS'!$n-'!$na'h!$iA+!s$=S7Gf0O4!wO,WQ6kQ7G!wc0W!$E<@!wc~!wc7!$DwM!u?$g02<CS7H!{q'Bp+01YQ3{O2S7IQ1IQ2FO!%lb1!sI&]O2S7J!$y^+W!$J{$7KO1O3S7LQ2:O2p+01UQ7HQ!s6$f2Q1FO4O4!su,!t3%!$Hz'Y!$Hz~!$HzQ7K!$Hp,7M!vwLS7NQ4eO2!vV1!vI%6iQ7N!$q$&;O1S7OO1S7P!sT&2:O2O2S7QeQ7Qeg02<^S7RQ7N!v:&0g02=gS7S!$IQ$>GS7TO2S7Ug02?PS7V!u-$TQ1EQ4eO!yI$7UQ!s=,PQ7PO4Q41Q7U!{b%S7WO3eQ7R!wGA!{,~!{,7!w4N!u'%7WO3Q7H!#={+2FO2S7XQ1YQ2FQ1`O2S7Y!$Rt%!$_],!zq%ZO2S7[!sB'!$Hy&!sB%\O2S7]!sB'!$@@&!sB%^O2S7_!sB'!$7_&!sB%!t@$a!sB'!$-~&!sB%bO2S7c!sB'!#~E&!sB%dO2S7e!sB'!#ud&!sB%fO2S7g!sB&!#m''!sB%hO2S7i!sB'!#dJ&!sB%jO2S7k!sB'!#[i&!sB%lO2S7m!sB'!#S0&!sB%nO2S7o!sB'!#JO&!sB%pO2S7q!sB'!#An&!sB%rO2S7s!sB&!wV%!#3&$X!sG&tO2S7!vN$7t!s9&vO2S7w!{h$S7xO2S7yO2S7zO2S7{O2S7|O2S7}O2S7~O2S80O2S81O2S82O2S83O2S84O2S85O2Q7HQ7XQ7Y!#B<lMp+0!$r\&86!uK%!s9$!$pu4f!sL$O!$^_087!#G7-p-!{P$!$]~<Q!$]y8Q!$]tX@0S88Q1@Q!s+%!$]&%!&;>1!s%;1Q!&B}&!s$9S89O2!sz&2EO2S8:O3!s6'e!#GE$!$_-,g02@SS8;!u#7f3O6S8<O7S8=Q!$^N&!$_[?6VQ6Wg02A7Q1@Q5}Q8:O3S8>!t;&!$_0Bi2P4__p!$pJ$P!w\&!zr&WQ1WQ89!uJ$!u?$S8?f0O!%~:$8@!xa'Jf1!um&AO!$_</!s+$Pf0Q1f!%#5'p+01cO!$np$!#Lq~!{]k86Q!zw4!zzs8<!{<WQ5}Q6YQ!$e;%[Q10Q1^O1O3S8B!xk&Q!y{:4O6O7O7S8C!yzI8>Q6YQ!s}+!yjC!yb%i2Q4__p!#Kj$Q!vU,1Uf!%=L$Yf0Q1`O2f2O2O2S8DQ1YQ8A!%'N2!y]&!s+$Qf0Q1eQ1VQ8?!%,x,S8E!yw2!$uW$!yw~O4Q7HQ7[Q85Q7HQ6@Q7Z!z3~!z0r6XQ8<O7!xl+6X!xBIS8F!#3%+6af1O2Q6c!ws5S8Gf0Q7ZQ3MfP!~L~!~L~!~L+!~It]!w?/]!w?KH!|M/6bO2Q6d!w?7If0Q6@!w?~!w?/!{l&]Q8!s/$6oQ7\!wS}Q8FQ!yo%\Q3PfO!yo~!yo~!yo%Q8HQ!wr%o!uB~!uB/!wr&_Q83!wr$rQ7^!wr~!wr+^Q3SfN!wr~!wr~!wr3r!uB~!uB/!wr&aQ82!wr$uQ7`!wr~!wr+`Q3VfM!wr~!wr~!wr3u!uB~!uB/!wr&cQ81!wr$xQ7b!wr~!wr+bQ3YfL!wr~!wr~!wr3x!uB~!uB/!wr&eQ80!wr${Q7d!wr~!wr+dQ3\fK!wr~!wr~!wr3{!uB~!uB/!wr&gQ7~!wr$~Q7f!wr~!wr+fQ3_fJ!wr~!wr~!wr3~!uB~!uB/!wr&iQ7}!s/$2Q7h!wr~!wr+hQ3bfI!wr~!wr~!wr272!uB~!uB/!wr&kQ7|!s/$5Q7j!wr~!wr+jQ3efH!wr~!wr~!wr35!uB~!uB/!wr&mQ7{!s/$8Q7l!wr~!wr+lQ3hfG!wr~!wr~!wr38!uB~!uB/!wr&oQ7z!s/$;Q7n!wr~!wr+nQ3kfF!wr~!wr~!wr3;!uB~!uB/!wr&qQ7y!s/$>Q7p!wr~!wr+pQ3nfE!wr~!wr~!wr3>!uB~!uB/!wr&sQ7x!s/$AQ7r!wr~!wr+rQ3qfD!wr~!wr~!wr3A!uB~!uB/!wr&wQ2:!s/$uQ7vg02AZp+01XO1g02Bm!s2&O4!$/1%!s$=!#|--g02D@S8J!$'+%Z!$/M~!$/MRt!$/M,8K!$'?KS8LQ4dO2S8M!%[^$8MQ1`O2!$'''!#v_$8JQ8LQ4fO2S8N!sO&N!#|P%!sO7iO2S8O!sO&O!sO>lO2S8P!sO&P!sO>oO2S8Q!sO&Q!sO>rO2S8R!sO&R!sO>uO2S8S!sO&S!sO>xO2S8T!sO&T!sO>{O2S8U!sO&U!sO>~O2S8!&7&%8V!sO=52O2S8W!sO&W!sO>5O2S8X!sO&X!sO>8O2S8Y!sO&Y!sO>;O2S8Z!sO&Z!sO=7OO2S8!&8}%8!&8}&!$5[%!s$=S8\eQ8\eg02EES8]!v6$0Q7SQ6MQ1@O2S8^Q7V!s4%Q4dQ1`!$5a$!s=0fQ26!s=6i!s=9l!s=9o!s=9r!s=9u!s=9x!s=9{!s=9~!s=852!s=95!s=98!s=9;!s=87O!s=&1Q8^O1S8_!#3&>O3S8`O2eQ8]!#5C@!$9I~!$9I5!#50MQ8`O2Q1FQ2:eQ2:eg02FOS8a!uF&[!%b-~!%b-W!}C%!#7m-b!ucN_!wt$!uTB!wt~!wt8!u7RQ7Hg02GY!$Hc%[!uC&\!wq~!wqYZ!wq4c!u`LS8dQ7Vg02HbS8eQ63g02Ii!&7/&EO3S8fg02K0S8gO4S8hO4S8i!#@\%!#6w$3GO!&&Y$WQ2F!$4f%!&H2$!#COk!$;q$!$;K$S8k!tG%!s9$!$;q4!$?k%8l!$;t2m!#D8-!$$U[!$9<O!$;c%8>!$:Z%3FO2O3!$2SO!tw&!$8k+WQ8A!so%!$8iGe!#H~~!#H~rkQ!wl4!wo]!$71J!wi'!$=}$nQ6WQ!%vM'!wjJ!$7718D!{v&8A!$>%%6!$7#B!$6n1e!$6n~!$6n'!#Ar'1WQ6iQ8d!%rd$8o!yv&!u<'o!u<,O2eg02KPS8pQ8dQ8fO2eQ63p-0g02LVQ8eQ63Q8hO3g02M3!#6:'8dg02N8!sF-S8qO4Q!sm&qO2n010!s#$20101eQ8ieQ1!$[2$NUS8r!sq-Q!#By$!sr$O2S8sQ8hQ41Q8s!#5U$tO4eQ!sX-!#7_?!#9|~!#9|6!#7BLQ8t!uu$O_p,2fxQ2Dg02PlQ8_Q41Q7SQ7TQ7TO2O1!v/$TQ4g!s?$TO1O3!#8]&Q41g02R0O1O5S8uQ4XQ41Q63O1g02S6S8vQ7WQ8`Q8tp+01]!v=~!v=G!s/%!#7p$[!#:v1!s$?S8wQ4F!vX%Q3u!&_Y%\Q3wg02TR!v9$!vB%LQ2M!vP00Q7Tg02U\Q4eg02VeQ2EO1O2!sW-O!sW,LQ2P!s40Q!s40R!s40S!s4,j!s/'m!s/&7P!sO,4!t/04!t/04!t/04!t/04S!s40T!s40U!s4,p!s/'s!s/'v!s/'y!s/'|!s/&50!s/'3!s/'6!s/'9!s/'<!t6-`!tD0a!s40b!s40cO1!z_,!s$aS8x!{@%WnS8yO1Q2LQ7!vd&!#Ni2!$QKI!s%~!s%K3@!$Rt>!s$wS8zO1!#R%7!vU%!sE$1S8{!#R67!s=8l!s=9o!s=9r!s=9u!s=9x!s=9{!s=9~!s=852!s=95!s=98!s=9;!s=87O!s=82M!s=9!#4:%!sB8N!s=9!t/:P!s=9Q!s=9R!s=9S!s=9T!v|9!uJ94!u-94!u-94!u-94!u-94!u-94!u-94!u-:U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=%!#ZSB!s$c!tF$eQ8fQ41Q8e!#@d&!#D$$8!%vP$!s@&Q40Q7S!s%'T!#`A%|Q6MO2S8}Q7TO2S8~Q7VQ!s4$!s/$|Q6MQ7V!sV%!#RQ$O4!$~e$5<!um&!sYDA!sY+9!sYK;!sY+6!sYK6!sY+3!sYK1!sY+0!sYJ2{!sY'4|!sYKx!sY+y!sYKr!sY+v!sYKk!sY+s!sYKe!sY+p!sYK^!sY+m!sYKX!sY+j!sYKJ!sY+gO!#d/$~!#AE?9S90Q7GQ62Q7Sg02Y5S91Q5t!%#Q$2S92Q7VQ!s9,Q!sU$O4S93O2Q1AQ92g02Z?Q2DQ!#Iv$64!#Iy&Q8vg02[AQ3u!#I|$g02\NQ1@Q8wO2Q8tO5Q!%$c&8Q93O3dQ65Q62!%-b$Q3uO1O2f4f3f2f1f0OL!'%A-g02\nS94!#N>%^!%,A~!%,AL!#K#,\!#K#M!#^t095g02^4Q90O1S96f0!$},$3~Q!&_:%2_9S97f0g02`Ag02aJQ7Wg02bSO2Q9!#nS$8gO3S98!$}c%44!%%>%`f1O2O3!#V-,0!vk%cWS99!#R3%]Q95Q90O4!',F4^!#Lk%]!',F2!$~j$!u1$d\!u1&:O2O1g02e_S9;Q95!s_$g02fg!sG&<O3!',w%!#p8$i2R1RpB012R!'2=1!xW+_!#dP~!#dPW]!xW]=Q!xM0!wu5a!wu8Q!wp+^Q9=!wp:_!wp&^!wp:=Q!wf%Q9;Q9=!ss&!wW3!wR%!'3I@`!t7&_!'3I8_!'3I<^O!'3ID`!'3I9`!'3I>!yJ2a!yJ~!yJY_!yJ]>!yJCc!yJB`Q9>!yJ:a!x9&`!yJ:>!yJ/>!ss&!yJ3!wA0b!wA~!wAY`!wA]?Q96f1!wA51Bf3f1O2!wG&d!wGBaQ9?!wG:b!wG&a!wG11!wG'?!wG/?!ss&!wG1!}cAd!t/&c!}c9c!}c=b!}cFd!}c:d!}c?!yB+d!yB~!yBYb!yB[Q96f3!y?86!y?-g!y?Bd!v7&e!v7~!v7S5m!|IX@!{W:e!zN&!'l}14!{W'@!{W/@!sP%!{W3!w'57!w'-h!w'Be!w'&f!z<~!z<Yd!#4X\A!w5:f!w5&e!w515!w5'A!w5/A!sP%!w50!#3d@h!t,&g!#3d8g!#3d<f!#3dEh!#3d9h!#3d>!y029!y0-j!y0Bh!y0&i!y0~!y0Yg!y0]B!y0:i!x%&!'pQ18!y0'B!y0/!w=&!y01!vY/!%LM&j!vY~!vYS8l!vOXC!vO:j!vO&i!vO19!vO'C!vO/!y^&!vO-!|WAl!t'&k!|W9k!|W=j!|WFl!|W:l!#==?!xJ'k!xJ&l!{}~!{}Yj!#=E\!xQ8m!wL&!'s81<!%Tp/m!u}~!u}Yk!~|]D!zs/!x\$l!zs1!vA3n!vA&m!sH$S9E!vD+=Q1IQ3MO1S9F!sH,O3S9G!%gV'!su%!s[3!vy+n!vy~!vyYl!vy]H!&z#$!vy%H!yP&1Q8y!}g$!v~;o!v~&n!v~&I!vI+>Q!vv%!s@%!#:e&ef0O1Q9Gg02gkS9JQ1<Q9FQ1<!t%420!t%&o!t%&K!t%+?f0!s?,O!%p<$2f0Q3Lg02hGS9LQ3LO1S9MO6!x2'!tg/!#4S$!tg'g02iN!#5B<21!tV%20!#5B7!s=&!#5B7o!#5BD21Q47O2S9N!#5E321Q49O2S9O!#5H4f?Q7H!uQ'!v7-!uQ&o!tb41Bf?Q3yO2!ti&nO1O3S9P!sH3{O2Q3|O3S9Q!u/$~Q!+M>-Af1O2Q!+M'+!#?{$S9R!sm2!uI%S!u>&0!s6&TO3S9!sN1!uV$V!sN,!s6$WO3S9XO2S9YO2S9ZO2S9[O2g02ihS9\Q16!y[$16f1!'_X%AQ16f2O1f1!#Vx$A!}F$Uf3f2O2!s/%1O2O3S9]!u/%!sI,2!uI$!s/$0!#9j'6f3O1!sA$!u_&S9^Q9]!sB&4O1!t$$!sB&g02jF!#g%%3f0n20!$73&12!s-%0i2S2b!x%%Si2T2b!%R?$T!s+$LQ!uJ49^!vx$S!s+$T!s+$Lf0Q1;Q1C!s+$!$'\'!,5v'2!s/035!$%$99_!+P{$9`Q1IQ9_O1S9a!%ub%9_O!,+_&!'hW$9`!v9$!s1$aO2O3dO4i2U1!%sV$US9b!x;'!td$!t&$Q1G!s2%O2dO3Q9aO3S9cQ!~H&`!~H82!~-$21!|o1A!|o&!s=%S9d!~H'Q9bQ9cQ!'dy$9a!sy83!sy%2!sy1B!sy&2!#3@02Q9`f0!#32'!th/Q9`!ti-9dO3f0i2V3Hms!u{$V!v%%Q9af0O!$@l$UQ7HQ9PQ9[g02jjS9e!{V+!+[y%x!+el,x!vF%3~eS9fO2S9g!#9Y-20!#9Y~!#9YW!%bN%9h!#9\Wig02kHS9jQ8xQ9fO2!%wo&9hO1S9kf;Q9fO1!#pt%9kO2!'iK'9gQ9kO3!xf&!%oM'o!$B9$!'ji+f0!#5:$20O1!yI+!'jB$oO1Q1Bf@Q3yO2f0O6i2W3Q1!'Kn$W!w~$QQ9ZQ!wy/H!wb%lO2S9m!#Gc&iQ!u8&l!u8,8jO1S9nf;Q9l!u8,n!u8/mQ9n!u8+9n!u%/3|!tz'g02lM!w6$!u\%IQ8j!']m+!}a%1<!#4v&I!$P8r2;!#?&$!$P5&2;!$P532=!$FM%!#8T'000!$mA/1!$K;?!$Jq@nQ!'TV%!%[{$!$Ja?!v&$A!s+$WQ1Jf0!$H;%E!'pS$!$JO$f0!+cD,!sd$!$J8~8!yx&{!yx'X2Q!&'g$X!yw$RQ9Y!#<F&{Q1AQ3~Q3K!#f5$!s6+Q!s62T!s62W!s62Z!s62]!s62`!s62c!s62f!s62i!s62N!s62o!s62lf1O3g02ljS9o!#@;+!s$1Q!#>8'Bf!s5$!'{[,2O2O3f0!v-,2O3Q9J!s3%Q!#yQ$!sb%Df0O2Q4;!|=&0!}c,CQ3KO2S9p!#6@/4!#6@~!#6@V22!#Om\jQ8x!u\$!#Hx$Ff?Q3K!#3s+F!#3s-pQ9F!vc%!#H2'!vc+E!vI&!&8|+!#Gf$Q9M!'y;,fD!sM$Q3L!#4c'3L!#4c/L!#6_'!tP%3LO2Q!s|$6i2Y1Q!{^$Y!s+%f3!#;i$012U!#@{$!{U-2!{U2!s61W!s62Z!s62]!s62`!s62c!s62f!s62i!s62N!s62o!s62l!z]%!{P>!uQ-3!uQ2!s61W!s62Z!s62]!s62`!s62c!s62f!s62i!s62N!s62o!s62l!s6$!uQ;Q!}=-4!}y24!}y1Qf4!}y,QQ!}y/F!}y<EQ3QO2S9r!}y06!}y~!}yY4!}ycQ!vn$1Q1IQ3SO1S9sfAQ3Q!~%,s!~%/rQ9s!~%,s!~%0G!vQ&t!~%1RQ9LQ3R!++C/fF!sR$Q3R!~-,R!~-0R!~-3RO2Q!t%$6!~%05!~%<T!xe$!{F/!s61Z!s62]!s62`!s62c!s62f!s62i!s62N!s62o!s62l!zU%!{F<!u?-5!u?2!s61Z!s62]!s62`!s62c!s62f!s62i!s62N!s62o!s62l!s6$!u?9Q!|y-6!}]26!}]1Tf6!}],TQ!}]/H!}]<GQ3TO2S9u!}]08!}]~!}]Y6!}]cT!vn$!}]%VO1S9vfCQ3T!}],v!}]/uQ9v!}],v!}]0I!vQ&w!}]1U!}]$U!}]1H!sR$Q3U!}],U!}]0U!}]3UO2Q!t%$!}]17!}]<W!xe$!{4/!s61]!s62`!s62c!s62f!s62i!s62N!s62o!s62l!zE%!{4:!u,-7!u,2!s61]!s62`!s62c!s62f!s62i!s62N!s62o!s62l!s6$!u,7Q!|U-8!}928!}91Wf8!}9,WQ!}9/J!}9<IQ3WO2S9x!}90:!}9~!}9Y8!}9cWO!}9,YO1S9yfEQ3W!}9,y!}9/xQ9y!}9,y!}90K!vQ&z!}91X!}9$X!}91J!sR$Q3X!}9,X!}90X!}93XO2Q!t%$!}919!}9<Z!xe$!zz/!s61`!s62c!s62f!s62i!s62N!s62o!s62l!z5%!zz8!ts-9!ts2!s61`!s62c!s62f!s62i!s62N!s62o!s62l!s6$!ts5Q!|1-:!|m2:!|m1Zf:!|m,ZQ!|m/L!|m<KQ3ZO2S9{!|m0<!|m~!|mY:!|mcZ!|m-\O1S9|fGQ3Z!|m,|!|m/{Q9|!|m,|!|m0M!vQ&}!|m1[!|m$[!|m1L!sR$Q3[!|m,[!|m0[!|m3[O2Q!t%$!|m1;!|m<]!xe$!zh/!s61c!s62f!s62i!s62N!s62o!s62l!y}%o!|[>]f;!ta2!s61c!s62f!s62i!s62N!s62o!s62l!s6$!ta3Q!{e-<!|I2<!|I1]f<!|I,]Q!|I/N!|I<M!&VI$9~!|I0>!|I~!|IY<!|Ic]!|I-_O1S:0fIQ3]!|I+:0!|I/~Q:0!|I+:0!|I0O!vQ%:1!|I1^!|I$^!|I1N!sR$Q3^!|I,^!|I0^!|I3^O2Q!t%$!|I1=!|I<`!xe$!zV/!s61f!s62i!s62N!s62o!s62l!ym%o!|7<`f=!tO2!s61f!s62i!s62N!s62o!s62l!s6$!tO1!w$-f>!{}2>!{}1`f>!{},`Q!{}/P!{}<OQ3`O2S:2!{}0@!{}~!{}Y>!{}c`!{}-bO1S:3fKQ3`!{},3!{}-:2Q:3!{},3!{}0Q!vQ&4!{}1a!{}$a!{}1P!sR$Q3a!{},a!{}0a!{}3aO2Q!t%$!{}1?!{}<c!xe$!zD/!s61i!s62N!s62o!s62l!y]%o!{k:cf?!t=2!s61i!s62N!s62o!s62l!s6$!t=/!v\-f@!{Y2@!{Y1cf@!{Y,c!{Y0R!{Y<QQ3cO2S:5!{Y0B!{Y~!{YY@!{Ycc!{Y-eO1S:6fMQ3c!{Y,6!{Y/5Q:6!{Y,6!{Y0S!vQ&7!{Y1d!{Y$d!{Y1R!sR$Q3d!{Y,d!{Y0d!{Y3dO2Q:7!{Y4A!{Y<f!xe$!z2/!s61N!s62o!s62l!yM%o!{G8ffA!t'2!s61N!s62o!s62l!s6$!t',!zQ/B!{52B!{51ffB!{5,f!{50T!{5<SQ3fO2S:8!{50D!{5~!{5YB!{5c!$&u,3hO1S:9fOQ3!$&u+:9!{5/8Q:9!{5,9!{50U!vQ&:!{51g!{5$g!{51T!sR$Q3g!{5,g!{50g!{53gO2Q!t%$!{51C!{5<i!xe$!yx/!s61o!s62l!y=%o!z{6ifC!sq2!s61o!s62l!s6$!sq'!z,/D!zi2D!zi1ifD!zi,i!zi0V!zi<UQ3iO2S:;!zi0F!zi~!ziYD!zici!zi-kO1S:<fQQ3i!zi,<!zi/;Q:<!zi,<!zi0W!vQ&=!zi1j!zi$j!zi1V!sR$Q3j!zi,j!zi0j!zi3jO2Q:=!zi4E!zi<N!xe$!yf/!s61l!y,%o!zW4NfE!s_2!s61l!s6$!s_%!ya/F!zE2F!zE1NfF!zE,N!zE0X!zE<WQ3NO2S:>!zE0H!zE~!zEYF!zEcN!zE-PO1S:?fSQ3N!zE,?!zE/>Q:?!zE,?!zE0Y!vQ&@!zE1O!zE$O!zE1X!sR$Q3O!zE,O!zE0O!zE3OO2Q!t%$!zE1G!zE<o!xe$!yT/F!yT-!sM-G!sM2G!sM&!y=/H!yy2H!yy1ofH!yy,o!yy0Z!yy<YQ3oO2S:A!yy0J!yy~!yyYH!yyco!yy-qO1S:BfUQ3o!yy,B!yy/AQ:B!yy,B!yy0[!vQ&C!yy1p!yy$p!yy1Z!sR$Q3p!yy,p!yy0p!yy3pO2Q:C!yy4I!yy<l!xe%o!yg0lfI!s;$!xq/J!yU2J!yU1lfJ!yU,l!yU0\!yU<[Q3lO2S:D!yU0L!yU~!yUYJ!yUc!$E?,3nO1S:EfWQ3!$E?+:E!yU/DQ:E!yU,E!yU0]!vQ&F!yU1m!yU$m!yU1\!sR$Q3m!yU,m!yU0m!yU3mO2Q!t%$!yU1K!yU29o!y30\fL!y32L!y3%!%c_'0i2Z2Hr!si$Zf0O1!$Sn,2110!s3&!sF?1!sF31!sF~!sF~!sF~!sFj!s+$0Q7HQ9UQ9X!$L_&T!yQ/9N!yQ29TO2Q9Sf7Q47Q62Q63Q9!s2$!-+y2{Q!-+12!-,3'yQ!-,<qlQ!-,<+2!}mAS:G!#K-%6!ug'W!ug0!#=d29WO2Q9Vf7Q49!ug-9Q!so,!&9u-!|X$Vi2[4__rc!s4$[!sv$Vi2\4Hinv!s4$\!+o9$n21!we%1012!wn&!sF$Ui2]3Hf!|X%]!sSE^3H!-,O%^!sSC!s+$1!sL'0!sL-12I!}y$_1e!u/$_i2`4Hsok!s4$`i2a3Hfb!s3$ai2b3Hv!s3%bi2c5Hpin!$Yd$ci2d4Hsc!$T_$di2e3Hs!v%%ei2f4G20'!s4$fi2g3B2!+xQ$gi2h3B!$PG%hi2i3B!$PZ%ii2j3B2!vy%ji2k3B2!%x@$ki2l3B2!$Nw$li2m3B2!$PJ$mi2n3B2!tQ%ni2o3B1!$P^$oi2p3B1!+i}$pi2q2B!s?%qi2r2B!s>%ri2s2B!sq%si2t3Hrr!s3$ti2u4F13!#5|$ui2v4F144!s4$v!wmEw4F15!$bA$w!sTEx4F16!s4%x!sTEy4F16!%wU$y!sTEz4F17!u<%z!sTE{4F18!u\%{!sTE|4F19!u\%|!sTE}4F2!s4&}!sTE~4F20!u\%~!sTD304F21!u\$30!sTE14F22!u\$31!sTE24F23!u\$32!sT?2!sT$33CS!|<$33i345Csp!,%1$34i353CPW!s3$5i363CI!s3%6i373CIP!s3$7i383CS!s@%8i393CS!s@%9i3:3CSI!s3$:i3;3CZ!sM%;i3<3CZO!s3$<i3=3CZ!sM%=i3>3CZS!s3$>i3?3Cf!sZ%?i3@3Cf!t%%@i3A3Cf!sZ%Ai3B3Cf!sZ%Bi3C3CfZ!s3$Ci3D3Co!sg%Di3E3Co!sg%Ei3F3Co!sg%Fi3G3Co!sg%Gi3H3Co!sg%Hi3I7Cnofast!s7$Ii3J6Chooks!s6$Ji3K5CTOT!vn$3Ki3L6Cflush!s6$Li3M3CWB!s3$Mi3N3CP!sP%Ni3O3CI!s3%Oi3P2C!tN%Pi3Q3CZ!tu%Qi3R3Csp!s3$Ri3S4Cre!tX%Si3T3G2!xd$3Ti3U2G!xb%Ui3V2HF!s2$Vi3W2rc!s2$Wi3X1M!s1$X!yA$Ro").
Qed.
End Call.
End FXG.
End Infl6A.

