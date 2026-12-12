(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith.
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Callee6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import IS6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflCtx6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6U Require Import InflWb0.   (* E9z (      ): sr_wb *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvW.   (* E9z window (      ): WCL *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflArmLib6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflArmLib6b.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflNeed6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflArmLib6c.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflArmLib6d.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import UpdWin6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateRc.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import InflateCall.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZChecksum.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflLoop6.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_Infl6 () := KReplay.lz_vm "#$X,C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option!sH/!uH4Z00C:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b3J6U8InflCtx67iframe6!t\25Logic2eq00C8!t6U8PropExec4getrK!v'D!w@>1Z!w9/!tk-4True01C!t'@4BvWfC9!u8U2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3sub!wRi5cv_sp!sri9INF_FRAME!svi6ic_ret!x{W5Hoare6ret_ok!vHmR!{hj5ic_sp!{f83and00!xh<2le!y+=add!tni8IMG6_TOP!sui;INF_SCRATCH!uP>t!uP=po!{s=6modulo!~,@1!w~mZP!yfm!srk4ic_S!sqjcv!sqk5ic_I0!vLm!sroNI!uZmP!tfn!sroNO!uZmWB!tfm!srpN!#?+8or!#@<j8ic_flush!sujcv!suo7ic_TOT!#Bxjcv!stn8ic_hooks!x]mfa!srnf!sri6cv_opq!ssi9ic_nofastI!#EW<!wfj6ic_o_Z!ssjoffimg!thoS!ssoI!ssoP!ssoW!~hmd_fZ!#K@Y6SymAux3sep!t^pS!stpI!stpP!stp!x6pZ!vVpZ!vVpZO!stp!vVpS!u`pS!y8pS!u`pI!tjpI!tjpP!stnsp47!sti9ic_SbelowC=!sv^5Infl66!s+$A3FXG4Call=!#]k%_slots!#7'ZMemRel4cell!uj]D6U6Segs6u8s6u_segsK!#a/:3nat!#^'3!sE2!#^-A;bv_unsigned!#`a9x00I!#ZdU6CatSim6msteps!#aMbmkst!u@A7Z_to_bv!z{jpc6_ret!x7g7s6u_romC4!#XS%5Lists4List2In!x-<4lis!xN?!sF%1!vw`9u64_rangeC!xl78eq_ind_r!#dAd6zw_mod!uD,!u|%7ListDef6Forall02I!#A9\Ex28sidecond00C!sobc_denot!smZ9!sm%Tac3mkEC!}Z<app!t0d6NoVals!snd2F0!udeF0'K!x1j5K!z4d4expr02!t`k6!#8j`<cell_read_at!~m+9micromega9SatDivModCZ_mod_nonneg!s,&!#ds;>pow_pos!sNC:pow!sJ&I!tK5:ZM!s1';!s_%!uV$!#t#=!#4/$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PE!zS%!stC3Op2!#uA-!u'81!uj<8B!t\&C!x[@CZ!sT$Checker_sound!#v?72eq01!va=bool00K!sFA1!tZA=!tZ0C!yQ<4find!#n0<mul!#n0<of_na!#nm<9mod_small!tM6;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!#=G8!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#E~?!~hG8!sJF5!}/E1!}/I3!sMI!t?F7!{{<!$'A&2!#CK_3rdn!$$Beed!tvD1!$0/:?!s<26BvBase=bytes_le_to_Z!#?Cc9symex_re!}u=4la!#4m-!#yE53!#EYB1!#Dh`9scs!#Dii=!t`%_of_rev!#7;73and!u$\!t8,7pins_ok!#8,<prod00I!#Bpi!#8v=!t7$!#<-E3!~lF3!smE4!#P?_;InflArmLib68mod64_lo!sxshi!~<fvv!y;d8vb_go!#K0f8f!spk7rg!sp$!#PE`6region00K!smh1!#A<A2!#3h`7flat_ok!#Pd<snd!t1a6sok!t0@fs!#55d8!x&&!xte;!#8g$!#F:$!uo`3cfg01!yda5aview00!#c0u7epi_rds!u[a9sym_state01!#Sjj3!sok!wCb6sentry!#:I[!vA5!#\8a3run!{Ge!uK$!t_%!}K<6length!#3caregs_ok!#3Fb_reg!~7e6reg_i!v^e7changed!soesr_pins!v=a5sr_i!#7Ibinv!wnd4s_pc!sia9mem!#Fn_!v2+_log!#R476!#hU$C!#3hdzw_u!#X'9x!#X'-!$U%50!#n>@5bv_eq!#jd;tra!yKc6sr_getC3!tU%7tactics<f_equal_hel!$Ju85False00".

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
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.Segs6u.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.Callee6u.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S.ISLayout.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.IS6.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S.InflMem.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflRod6.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflCtx6.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflArmLib6.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflArmLib6b.
Import OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflNeed6.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache.
Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.
(* [comment removed for export] *)

Lemma zrange : forall (P : Z -> Prop) (lo : Z) (n : nat),
  (forall i : nat, (i < n)%nat -> P (lo + Z.of_nat i)) -> forall m, lo <= m < lo + Z.of_nat n -> P m.
Proof.
  intros P lo n H m Hm. replace m with (lo + Z.of_nat (Z.to_nat (m - lo))) by lia. apply H. lia.
Qed.

(* [comment removed for export] *)
Lemma mod16_mod8 : forall a, a mod 16 = 0 -> a mod 2 ^ 3 = 0.
Proof.
  intros a H. change (2 ^ 3) with 8. apply Z.mod_divide in H; [|lia]. destruct H as [k Hk]. subst a.
  replace (k * 16) with ((k * 2) * 8) by lia. apply Z.mod_mul. lia.
Qed.
End FXG.
Ltac ub_align_side :=
  lazymatch goal with
  | |- ?a mod 2 ^ 3 = 0 => first [change (2 ^ 3) with 8; lia | apply mod16_mod8; lia]
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma saved_slots_bv : forall (P : reg -> Z -> Prop),
  P 1%bv 248 -> P 8%bv 240 -> P 9%bv 232 -> P 18%bv 224 -> P 19%bv 216 -> P 20%bv 208 -> P 21%bv 200 ->
  P 22%bv 192 -> P 23%bv 184 -> P 24%bv 176 -> P 25%bv 168 -> P 26%bv 160 -> P 27%bv 152 ->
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
    cm_rod : rod6_clear M;
    cm_sc : is6_scalars M (cv_S v) (ISP (cv_ZP v) (cv_WB v)) (iset_head s (cv_hd v));
    cm_lens : cells s6u_segs M (cv_S v + 168) 2 2 320 (arr_get (is_lens s));
    cm_work : cells s6u_segs M (cv_S v + 808) 2 2 288 (arr_get (is_work s));
    cm_codes : cells s6u_segs M (cv_S v + 1384) 4 4 1444 (arr_get (is_codes s));
    cm_win : cv_WN v <> 0 -> cells s6u_segs M (cv_WB v) 1 1 (cv_WN v) (arr_get (is_window s));
    cm_in : cells s6u_segs M (cv_I0 v) 1 1 (cv_NI v) (arr_get (ic_input c));
    cm_out : cells s6u_segs M (cv_P0 v) 1 1 (ic_next_out c) (arr_get (ic_outbuf c));
    cm_zs : izs6 v M c;
    cm_map_f : mapped M (cv_sp v - INF_FRAME - INF_SCRATCH) (INF_FRAME + INF_SCRATCH);
    cm_map_Z : mapped M (cv_ZP v) 112;
    cm_map_S : mapped M (cv_S v) 7176;
    cm_map_P : mapped M (cv_P0 v) (cv_NO v);
    cm_map_W : cv_WN v <> 0 -> mapped M (cv_WB v) (cv_WN v) }.

  Lemma LMEM_of_CMEM : forall s c r M,
    CMEM s c M -> iframe6 v M ->
    cell s6u_segs M (cv_sp v - INF_FRAME + 88) 8 (ir_out r) ->     (* [comment removed for export] *)
    cell s6u_segs M (cv_sp v - INF_FRAME + 112) 8 (ir_left r) ->   (* [comment removed for export] *)
    ir_put r = ic_next_out c -> LMEM v (mkW s c r) M.
  Proof.
    intros s c r M HM HF HO HL Hp. destruct HM. constructor; cbn [w_s w_c w_r]; rewrite ?Hp; assumption.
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
    assert (DJ : forall a n, (cv_sp v <= a \/ a + n <= cv_sp v - 256) -> disj_franges [(cv_sp v - 256, 256)] a n).
    { intros a n Ha x Hx [Hin|Hin]; [cbn in Hin; lia | exact Hin]. }
    constructor.
    - intros x Hx. rewrite (Hag x); [exact (Mrod x Hx)|]. intros [Hin|Hin]; [| exact Hin]. unfold ROD6_LO, ROD6_HI in Hx. clear - Hx Hin Csp. lia.
    - unfold is6_scalars in *. eapply (fields_agree_out s6u_segs _ M M' _ is6_layout _ is6_SIZE Msc is6_layout_within Hag); [| lia | unfold is6_SIZE; lia].
      apply DJ. unfold sep in CfS. unfold is6_SIZE. clear - CfS CS. lia.
    - eapply (cells_agree_out s6u_segs _ M M'); [exact Hag | apply DJ; unfold sep in CfS; clear - CfS CS; lia | cbn; lia | lia | lia | exact Mlens].
    - eapply (cells_agree_out s6u_segs _ M M'); [exact Hag | apply DJ; unfold sep in CfS; clear - CfS CS; lia | cbn; lia | lia | lia | exact Mwork].
    - eapply (cells_agree_out s6u_segs _ M M'); [exact Hag | apply DJ; unfold sep in CfS; clear - CfS CS; lia | cbn; lia | lia | lia | exact Mcodes].
    - intros HW. eapply (cells_agree_out s6u_segs _ M M'); [exact Hag | apply DJ; unfold sep in CfW; clear - CfW CWB HW; lia | cbn; lia | lia | lia | exact (Mwin HW)].
    - destruct (Z.eq_dec (cv_NI v) 0) as [E|E].
      + intros i Hi. exfalso. lia.
      + eapply (cells_agree_out s6u_segs _ M M'); [exact Hag | apply DJ; specialize (CfI ltac:(lia)); unfold sep in CfI; clear - CfI CI0 E; lia | cbn; lia | lia | lia | exact Minp].
    - destruct (Z.eq_dec (cv_NO v) 0) as [E|E].
      + intros i Hi. exfalso. lia.
      + eapply (cells_agree_out s6u_segs _ M M'); [exact Hag | apply DJ; specialize (CfP ltac:(lia)); unfold sep in CfP; clear - CfP CP0 E Hput; lia | cbn; lia | lia | lia | exact Mout].
    - eapply (izs6_agree v C _ M M' c Mzs Hag). apply DJ. unfold sep in CfZ. clear - CfZ CZP. lia.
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
    - intros x Hx. rewrite wbytes_inside; [exact (Mrod x Hx) | lia | cbn; lia |]. unfold offimg, IMG6_TOP in CoS. unfold ROD6_LO, ROD6_HI in Hx. clear - Hx CoS CS. cbn. lia.
    - apply (is6_upd_mode_h M (cv_S v) _ s m Msc); [clear - CS; lia | unfold is6_SIZE; clear - CS; lia].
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
    - open_zs Mzs. unfold izs6. repeat match goal with |- _ /\ _ => split end;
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
    intros F M M' b bs Hag H1 H2. pose proof (ic_sp _ C) as Csp. unfold INF_FRAME, INF_SCRATCH, IMG6_TOP in *.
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
    unfold iframe6, INF_FRAME; split;
    [ lazymatch goal with |- forall r o, In (r, o) saved_slots -> cell s6u_segs ?Mx (?base + o) 8 _ =>
        apply (saved_slots_bv (fun (r : reg) (o : Z) => cell s6u_segs Mx (base + o) 8 (bv_unsigned (getr (cv_R0 v) r)))) end;
      first [tower_cell | match goal with |- ?G => idtac "IFRS LEFT" G end]
    | repeat match goal with |- _ /\ _ => split end; rewrite ?Z.add_0_r; first [tower_cell | match goal with |- ?G => idtac "IFR LEFT" G end] ].

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
  Definition pro_pins : list (Z * expr) := [(2, EAdd (EVar 32%nat) (ELit 256)); (10, EVar 34%nat); (11, EVar 35%nat)].
  (* [comment removed for export] *)
  Definition pro_rds : list (option expr) :=
    [RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 33%nat); RVal (EVar 34%nat); RVal (EVar 45%nat);
     RVal (EAdd (EVar 37%nat) (EVar 38%nat)); RVal (EAdd (EVar 43%nat) (EVar 44%nat));
     RVal (EVar 36%nat); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat)].

  (* [comment removed for export] *)
  (* E9p (      ): the padded entry record: W1M with in = avail_in + IPAD (RINV ties in to the padded input's length;
     the stack slot keeps the real avail_in, NI - IPAD) *)
  Definition W1Mp (s : inflate_state) (c : icall) : iw :=
    wset_r (W1M s c) (irset_in (w_r (W1M s c)) (ic_avail_in c + IPAD)).

  Lemma pro_run : forall s (c : icall) M,
    CMEM s c M ->
    HEAD <= is_mode s <= MEM -> 0 <= is_bits s < 64 -> 0 <= is_hold s < 2 ^ 64 ->
    ic_avail_in c = cv_NI v - IPAD -> ic_avail_out c = cv_NO v -> ic_next_in c = IPAD -> ic_next_out c = 0 ->
    0 < cv_fa v -> 0 < cv_ff v ->
    getr (cv_R0 v) 2 = zw (cv_sp v) -> getr (cv_R0 v) 10 = zw (cv_ZP v) -> getr (cv_R0 v) 11 = zw (cv_flush v) ->
    let s1 := s_entryM s in
    let w1 := W1Mp s c in
    exists R1 M1,
      msteps s6u_segs (mkst (cv_R0 v) (Z_to_bv 64 pc6_inflate) M s6u_rom) (mkst R1 (Z_to_bv 64 (arm6_pc (is_mode s1))) M1 s6u_rom)
      /\ LMEM v w1 M1 /\ RETC v w1 M1 /\ LFIX v R1 /\ LVARS v w1 R1 /\ getr R1 27 = zw (-3)
      /\ agree_out [(cv_sp v - INF_FRAME, INF_FRAME); (cv_S v + 8, 4)] M M1
      /\ (forall x, M x <> None -> M1 x <> None).
  Proof.
    intros s c M HM Hmode Hbits Hhold Hai Hao Hni Hno HFA HFF G2 G10 G11. cbv zeta.
    open_ictx C. pose proof HM as HM0. open_cmem HM. open_zs Mzs. unfold mapped in *.
    pose proof (is6_strm _ _ _ _ Msc) as C0. cbn [q_strm] in C0. rewrite Z.add_0_r in C0. rewrite Z.add_0_r in Z0.
    unfold HEAD, MEM in Hmode.
    pose proof (is6_mode_h _ _ _ _ Msc) as C8. pose proof (is6_hold_h _ _ _ _ Msc) as C80. pose proof (is6_bits_h _ _ _ _ Msc) as C88.
    assert (P2 : getr (cv_R0 v) 2 = zw (cv_sp v - 256 + 256)) by (rewrite G2; f_equal; lia).
    pose proof (s_entryM_fields s) as (Eh & Eb & Ew & Ewb & Ewbits & Ews).
    assert (Hput : 0 <= ic_next_out c <= cv_NO v) by (clear - Hno CP0; lia).
    (* [comment removed for export] *)
    assert (MAIN : forall bm : bool, (if bm then is_mode s <> TYPE else is_mode s = TYPE) ->
      exists R1 M1,
        msteps s6u_segs (mkst (cv_R0 v) (Z_to_bv 64 pc6_inflate) M s6u_rom) (mkst R1 (Z_to_bv 64 pc6_disp) M1 s6u_rom)
        /\ CMEM (s_entryM s) c M1 /\ LMEM v (W1Mp s c) M1 /\ RETC v (W1Mp s c) M1 /\ LFIX v R1 /\ LVARS v (W1Mp s c) R1
        /\ agree_out [(cv_sp v - INF_FRAME, INF_FRAME); (cv_S v + 8, 4)] M M1
        /\ (forall x, M x <> None -> M1 x <> None)).
    { intros bm Hbm.
      assert (Es : s_entryM s = if bm then s else iset_mode s TYPEDO).
      { unfold s_entryM. destruct bm; [rewrite (proj2 (Z.eqb_neq _ _) Hbm) | rewrite (proj2 (Z.eqb_eq _ _) Hbm)]; reflexivity. }
      destruct bm.
      - arm_symexP pro_pins ilS 90%nat [true; true; true; true; true; true; true; true; true; true; true] pro_rds
          (@nil (Z * expr)) [(45%nat, 16211); (46%nat, 2 ^ 64); (47%nat, 2 ^ 64)] v
          (mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (ic_avail_in c + IPAD) (ic_avail_out c) Z_OK)
          [is_mode s; cv_fa v; cv_ff v] NoVals F0
          (mkst (cv_R0 v) (Z_to_bv 64 pc6_inflate) M s6u_rom) R1 HR1 Hfr1 Hms1.
        all: cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret].
        all: try arm_side.
        all: try ub_align_side.
        all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "LEFTP1" G end.
        replace (Z.lxor (cv_S v + 168) (-1)) with (- (cv_S v + 169)) in Hms1 by (rewrite Z.lxor_m1_r; unfold Z.lnot; lia).   (* [comment removed for export] *)
        lazymatch type of Hms1 with msteps _ _ (mkst _ _ ?Mx _) =>
          assert (A1 : agree_out [(cv_sp v - INF_FRAME, INF_FRAME)] M Mx) by (unfold INF_FRAME; agree_tower);
          assert (Gr1 : forall x, M x <> None -> Mx x <> None) by grows_tower;
          pose proof (CMEM_agree_frame s c M Mx HM0 Hput A1 Gr1) as HM1;
          set (M1 := Mx) in *
        end.
        exists R1, M1. split; [subst M1; by_run Hms1|]. rewrite Es. split; [exact HM1|].
        assert (HL : LMEM v (W1Mp s c) M1).
        { unfold W1Mp, W1M. rewrite Es. apply (LMEM_of_CMEM _ c _ M1 HM1); [| | | reflexivity]; subst M1.
          - rewrite ?szwrap32_small by (clear - Cflush; lia). rewrite Hai. clear - CS Csp CfS. unfold sep in CfS. iframe_tower.
          - cbn [ir_out]. rewrite Hao. unfold INF_FRAME. clear - CS Csp CfS CP0. unfold sep in CfS. tower_cell.
          - cbn [ir_left]. rewrite Hao. unfold INF_FRAME. clear - CS Csp CfS CP0. unfold sep in CfS. tower_cell. }
        split; [exact HL|].
        split. { unfold RETC, W1Mp, W1M, INF_FRAME. cbn [w_r ir_ret]. subst M1. unfold Z_OK. tower_cell. }
        split.
        { unfold LFIX, INF_FRAME. repeat match goal with |- _ /\ _ => split end;
            first [ lazymatch goal with |- getr _ ?n = _ => symex_reg HR1 n as Q; rewrite Q; first [reflexivity | f_equal; lia] end
                  | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr1 n eq_refl); first [assumption | reflexivity] end
                  | match goal with |- ?G => idtac "LFIX LEFT" G end ]. }
        split.
        { unfold LVARS, W1Mp, W1M. cbn [w_r ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next]. rewrite Es.
          repeat match goal with |- _ /\ _ => split end;
            first [ lazymatch goal with |- getr _ ?n = _ => symex_reg HR1 n as Q; rewrite Q; first [reflexivity | f_equal; lia] end
                  | match goal with |- ?G => idtac "LVARS LEFT" G end ]. }
        split; [subst M1; unfold INF_FRAME | subst M1; grows_tower].
        apply (agree_out_weaken [(cv_sp v - INF_FRAME, INF_FRAME)]); [agree_tower | intros x Hx; cbn [in_franges] in Hx |- *; tauto].
      - arm_symexP pro_pins ilS 90%nat [true; true; true; true; true; true; true; true; true; true; false] pro_rds
          (@nil (Z * expr)) [(45%nat, 16211); (46%nat, 2 ^ 64); (47%nat, 2 ^ 64)] v
          (mkIR (ic_next_in c) (ic_avail_in c) (ic_next_out c) (ic_avail_out c) (is_hold s) (is_bits s) (ic_avail_in c + IPAD) (ic_avail_out c) Z_OK)
          [is_mode s; cv_fa v; cv_ff v] NoVals F0
          (mkst (cv_R0 v) (Z_to_bv 64 pc6_inflate) M s6u_rom) R1 HR1 Hfr1 Hms1.
        all: cbn [ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret].
        all: try arm_side.
        all: try ub_align_side.
        all: match goal with |- exists _ _, _ => idtac | |- ?G => idtac "LEFTP2" G end.
        replace (Z.lxor (cv_S v + 168) (-1)) with (- (cv_S v + 169)) in Hms1 by (rewrite Z.lxor_m1_r; unfold Z.lnot; lia).   (* [comment removed for export] *)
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
        exists R1, M1. split; [subst M1; by_run Hms1|]. rewrite Es. split; [exact HM1|].
        assert (HL : LMEM v (W1Mp s c) M1).
        { unfold W1Mp, W1M. rewrite Es. apply (LMEM_of_CMEM _ c _ M1 HM1); [| | | reflexivity]; subst M1.
          - rewrite ?szwrap32_small by (clear - Cflush; lia). rewrite Hai. clear - CS Csp CfS. unfold sep in CfS. iframe_tower.
          - cbn [ir_out]. rewrite Hao. unfold INF_FRAME. clear - CS Csp CfS CP0. unfold sep in CfS. tower_cell.
          - cbn [ir_left]. rewrite Hao. unfold INF_FRAME. clear - CS Csp CfS CP0. unfold sep in CfS. tower_cell. }
        split; [exact HL|].
        split. { unfold RETC, W1Mp, W1M, INF_FRAME. cbn [w_r ir_ret]. subst M1. unfold Z_OK. tower_cell. }
        split.
        { unfold LFIX, INF_FRAME. repeat match goal with |- _ /\ _ => split end;
            first [ lazymatch goal with |- getr _ ?n = _ => symex_reg HR1 n as Q; rewrite Q; first [reflexivity | f_equal; lia] end
                  | lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr1 n eq_refl); first [assumption | reflexivity] end
                  | match goal with |- ?G => idtac "LFIX LEFT" G end ]. }
        split.
        { unfold LVARS, W1Mp, W1M. cbn [w_r ir_have ir_put ir_left ir_hold ir_bits ir_out ir_next]. rewrite Es.
          replace (is_hold (iset_mode s TYPEDO)) with (is_hold s) by (destruct s; reflexivity).
          replace (is_bits (iset_mode s TYPEDO)) with (is_bits s) by (destruct s; reflexivity).
          repeat match goal with |- _ /\ _ => split end;
            first [ lazymatch goal with |- getr _ ?n = _ => symex_reg HR1 n as Q; rewrite Q; first [reflexivity | f_equal; lia] end
                  | match goal with |- ?G => idtac "LVARS LEFT" G end ]. }
        split; [subst M1; unfold INF_FRAME; agree_tower | subst M1; grows_tower]. }
    (* [comment removed for export] *)
    destruct (Z.eq_dec (is_mode s) TYPE) as [ET|NT];
      [destruct (MAIN false ET) as (R1 & M1 & Hms1 & HM1 & HL & HRC & HF & HV & AG & Gr)
      |destruct (MAIN true NT) as (R1 & M1 & Hms1 & HM1 & HL & HRC & HF & HV & AG & Gr)]; clear MAIN.
    all: assert (Hm1 : HEAD <= is_mode (s_entryM s) <= HEAD + 30)
           by (unfold s_entryM; destruct (is_mode s =? TYPE); [destruct s; cbn; unfold HEAD, TYPEDO; lia | unfold HEAD; lia]).
    all: pose proof HF as HF'; unfold LFIX in HF'; destruct HF' as (Q2 & Q27 & _).
    all: destruct (disp6u v (s_entryM s) _ _ R1 M1 C HL Q2 Q27 Hm1) as (R2 & Hms2 & G26 & Hfr2).
    all: exists R2, M1; split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
    all: split; [exact HL|]; split; [exact HRC|].
    all: split; [unfold LFIX in HF |- *; repeat match goal with |- _ /\ _ => split end;
                 (lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr2 n eq_refl) end; first [exact (proj1 HF) | apply HF | tauto | match goal with |- ?G => idtac "LFIX2 LEFT" G end])|].
    all: split; [unfold LVARS in HV |- *; repeat match goal with |- _ /\ _ => split end;
                 (lazymatch goal with |- getr _ ?n = _ => rewrite (Hfr2 n eq_refl) end; first [apply HV | tauto | match goal with |- ?G => idtac "LVARS2 LEFT" G end])|].
    all: split; [exact G26|]; split; [exact AG | exact Gr].
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)

  (* [comment removed for export] *)
  Lemma iframe6_slots : forall M, iframe6 v M ->
    cell s6u_segs M (cv_sp v - 256 + 248) 8 (bv_unsigned (getr (cv_R0 v) 1))
    /\ cell s6u_segs M (cv_sp v - 256 + 240) 8 (bv_unsigned (getr (cv_R0 v) 8))
    /\ cell s6u_segs M (cv_sp v - 256 + 232) 8 (bv_unsigned (getr (cv_R0 v) 9))
    /\ cell s6u_segs M (cv_sp v - 256 + 224) 8 (bv_unsigned (getr (cv_R0 v) 18))
    /\ cell s6u_segs M (cv_sp v - 256 + 216) 8 (bv_unsigned (getr (cv_R0 v) 19))
    /\ cell s6u_segs M (cv_sp v - 256 + 208) 8 (bv_unsigned (getr (cv_R0 v) 20))
    /\ cell s6u_segs M (cv_sp v - 256 + 200) 8 (bv_unsigned (getr (cv_R0 v) 21))
    /\ cell s6u_segs M (cv_sp v - 256 + 192) 8 (bv_unsigned (getr (cv_R0 v) 22))
    /\ cell s6u_segs M (cv_sp v - 256 + 184) 8 (bv_unsigned (getr (cv_R0 v) 23))
    /\ cell s6u_segs M (cv_sp v - 256 + 176) 8 (bv_unsigned (getr (cv_R0 v) 24))
    /\ cell s6u_segs M (cv_sp v - 256 + 168) 8 (bv_unsigned (getr (cv_R0 v) 25))
    /\ cell s6u_segs M (cv_sp v - 256 + 160) 8 (bv_unsigned (getr (cv_R0 v) 26))
    /\ cell s6u_segs M (cv_sp v - 256 + 152) 8 (bv_unsigned (getr (cv_R0 v) 27)).
  Proof.
    intros M HF. unfold iframe6, INF_FRAME in HF. destruct HF as [Fsv _].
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
    iframe6 v M -> getr R 2 = zw (cv_sp v - INF_FRAME) -> getr R 10 = zw rc ->
    exists R',
      msteps s6u_segs (mkst R (Z_to_bv 64 pc6_ret) M s6u_rom) (mkst R' (getr (cv_R0 v) 1) M s6u_rom)
      /\ getr R' 10 = zw rc /\ getr R' 2 = zw (cv_sp v)
      /\ (forall r : reg, In r [1; 18; 9; 19; 20; 21; 22; 25; 24; 23; 26; 27; 8]%bv -> getr R' r = getr (cv_R0 v) r)
      /\ getr R' 3 = getr R 3 /\ getr R' 4 = getr R 4.
  Proof.
    ltac2:(KReplay.run1z (kr_t_Infl6 ()) [] "#/%Jp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19!s7%:O1S1;O1S1<O2S1=Q1<g003LS1>Q!ss&8!sP%?O1pB1!td%3nS1@g004Lp,1vf1O2g005ZS1A!sf%64S1Bf3g0076S1CQ!tm$7YS1D!t[/Eg0087S1Fg008SS1GQ15Q1EO2dO3S1H!s{$96S1Ig00:;S1Jg00:XS1Kp,1vO1g00;dS1LO2S1MO1O3Q!tM$Q1Bf4Q!tC$Q!t>&!v@$NO1S1OQ1FQ!t7&O!t7&PO2Q1If2O1O3g00=4p,1vp,1C!tO$>AQ1Bg00?BS1Q!tG%!t'-3O1!sx-!s7%!s}&RO2S1S!tu$@N!sy0AZS1Tg00B5S1Ug00BQS1VQ1Vg00BnQ1L!sK$D=S1WO2Q!ud'O2Q!s[$EOS1XQ!uz-EkS1YQ1E!tM$1!s%1!w/&ZO1S1[O1S1\O1S1]O1S1^O2S1_O2!vS$@g00FHS1`!t#+!st$9O1S1aO2S1bg00FhS1cO3S1dO2S1e!tt$GF!uP,Q1TQ1XQ1cg00HRS1f!u/-!s?$VQ!s:'!w_'!s%+!tp$gO1!t~%hO1S1iO2Q!to,Q1`!sd1!{'$jO2S1kQ1cO3O2!t_$I^!t_9JiS1l!t_6l!t_71!s/'!tW$mO1S1n!tj%!tn%oO2S1p!tl3!sq+!vP$q!td/L4!td9M@S1r!td6r!xL+NLS1s!sH,_!sM&U!u#$!~+$tQ!sG/X!s4+Q!y+,!xd$uO2S1vO2!s$%g00OX!tc9PdS1w!tc6w!tc+R0S1x!tc8cQ!s?/X!s4+Q!tH0S<!tH2U!tH%THS1y!se'S1z!tK-y!tK+UTS1{!tK0g00V`S1|!sU$!wU%!sG&!wJ$!s:'y!s:-!tF&!uk&Q!sw/U!sd-!|f24O1S1}O1S1~O1S20O2S21O2!v]-!t4+!y00!tH+aO2S22!y0+!v/+W:!v/9XIS23!ti/!s4'!zn'!~B+24O1!ss&YX!ss9ZfS25!wc/!s4'!u^-:O1S26O2S27!st&\!zy3!sw,]CS28!sw0!s4&Q!sd%!sU2^OS29!sU09!sU5!sR&_[S2:!sR0:!sR0!tk&`hp!#6W-b8S2;g00bT!s=0caS2<!#3D,i!s<$dn!uO-2<!}v-o!sF$f;!uo/!xK%!|w+S2=!sZ$!}_&!s@-!#;j'gH!sf5!|&+S2>!sf$!|b&!s@-!sf+hU!tn2!y\+!zk+g00ib!ua0k0S2?Q1JQ1MQ1WO2S2@!|M$L!s4&A!u}04g00l2!t5/?Q2@Q2A!v'04g00m@!sL/=!sO-!ux44!u8+n!#;=,Q2>!s[-!um4!s[,o\!t^8!us44g010j!sR1!uR-!u831!zZ%!sR:!u;5g013F!sX>!u85g014T!sX>!u885!x,-!vv&!u/-!v|?170p!v|3!sa0!w&=18>!tv2!s^/!tv89L!sX2!tg3!v0::Zp!uV4!sa5!tA5!ty+;!~@-!u\'!t83!sg@=6!sg-1U!#@o,!#8'-~!#6C$BO2S2!|X$1>D!s^2pQ2@!s@$?TfUfSO2Q1Tg01A5S2Dg01B8S2EfU!||$J!#A}0!#?2$:!t1%FO1S2GO2S2H!#?[0\!#?F'2IO2S2Jg01CES2KQ!s%7g01CdS2L!sW%MO1S2NO1S2OO1S2PO1S2QO1S2RO1S2Sg01DCS2TQ1;Q1SO2S2UO5Q1TQ2DQ!u''!t]32Q1[!#A&,2VO2S2WQ2SQ!sn&BQ!#G62j!#G1,j!#G+$2XO2O2S2Y!t>D1Q!#D-&!t>%ZO2S2[!t>@!x%%7O1S2\O1S2]!tN,2]!tN&^!tN%_!tN;mO1S2`O2S2a!t:C2Q!t5%bO1S2c!t:-c!t:&d!t:%e!ubG1Q24O1S2fO1S2!uo+S2hO2S2i!umE!tY%jO1S2k!tY-k!tY&l!tY%m!xUF!tQ%!#F^'S2oO2S2p!v+E1!z/$qO1S2r!tQ-r!tQ&s!tQ%t!v+G2!v+&uO1S2v!tY,wO2S2x!xsF!tY$yO1S2z!tY-z!tY&{!tY%|!v+G!tQ$}!tQ,~O2S30!v+F}O1S31O1S32!tQ,32!tQ%33!tQ$34!tQD~!tI+35O2S36!tI?20!ud-0!t9&7!t9%8!t9C3!||,39O2S3:!u\B2!uY$;!uT-;!tA&<!tA%=!tAC2y!tA,>O2S3?!tACvO1S3@!tA-@!tA&A!tA%B!tADq!tA,CO2S3D!tACnO1S3E!tA-!#W8%3F!tA%GO5!t>?j!t>,HO2S3I!t>CgO1S3J!t>-J!t>&K!t>%LO5!#Fq&!s$3!uq,VQ2J!zcC!#WS$O3S3MO2S3NO2S3O!v^/VQ!#80EO3S3PO2S3QO2S3R!sf2!#7X?2]!sf&SO2S3TO2S3U!sf2!#7+?2c!sf&VO2S3WO2S3X!sf2!#69?2k!sf&YO2S3ZO2S3[!sf2!#5N?2r!sf&\O2S3]O2S3^!sf2!#4[?2z!sf&_O2S3`O2S3a!sf1!#3p@32!sf&bO2S3cO2S3d!sf2!#35DO3S3eO2S3fO2S3g!sf2!~b@!~Z$O3S3hO2S3iO2S3j!sf2!~/@!~#$O3S3kO2S3lO2S3m!sf2!}T@!}L$O3S3nO2S3oO2S3p!}C+VQ!|yA!|q$O3S3qO2S3rO2S3s!|h;g01DmS3tQ1=!s%$Tg01EGS3uQ2Eg01FKS3vp,2fxfYg01GMQ1;g01H3S3wO2S3xfXg01IAS3yO5Q!sQ'0Q3NfXQ3yO5O3Q!#WR%<Q1Bf0!|n'O!tq&zO2S3{Q1IfW!#c_$!sS7!v''|O2Q1I!#a_+1S3}O3S3~!s]$6Q15O1S40g01JMQ40f!s0$dS41Q40Q3MQ!s/&V!s/'S!s/'Y!s/'\!s/'_!s/'b!s/'k!s/'h!s/'e!s/'n!s/'q!s/'Pg01KDS42Q40O1S43O!s$>S44!uk,2f1O2S45!xF/!s9%6O3!#Ib$i201rpB1120S47!vQ9D!#Y$+!v[%48O2S49Q1BfYQ48O2!#gl-!s]+t!sS&:O2S4;!sS&:O2!#Zd-i212R'pB0121O2f0!zT&X!#7>%!#6g0Y!#6g%!#6=0Y!#6=%!#5k0Y!#5k%!#5A0Y!#5A%!#4o0Y!#4o%!#4E0Y!#4E%!#3s0Y!#3s%!#3I0Y!#3I%!~w1Y!~w&!~M1Y!~M&!}{1Y!}{&!}Q-Y!}Q&!}#=!se,Z!v98Z!v98Z!v98Z!v98Z!v98Z!v98Z!v98Z!v98Z!v98Z!v98Z!v95Z!v9BQ!#43,Q3uQ2E!#3V']Q3xf\Q!#3j4\!#3j3!#3R$[!#3R&!~y%!|3/!{i%]!{i1!{Q%]!{Q4!{K4\!wz8]!wz8]!wz8]!wz8]!wz8]!wz8]!wz8]!wz8]!wz8]!wz8]!wz5]!wzC!sc+^!uy8^!uy8^!uy8^!uy8^!uy8^!uy8^!uy8^!uy8^!uy8^!uy5^!uy@!zs>aQ3xf`!zs6`!zs:_!zsCa!zs7a!zsE`!wb8a!wb8a!wb8a!wb8a!wb8a!wb8a!wb8a!wb8a!wb8a!wb5a!wbA!sa+b!ua8b!ua8b!ua8b!ua8b!ua8b!ua8b!ua8b!ua8b!ua5b!ua>!zC>eQ3xfd!zC6d!zC:c!zCCe!zC7e!zCEd!wJ8e!wJ8e!wJ8e!wJ8e!wJ8e!wJ8e!wJ8e!wJ8e!wJ5e!wJ?!s_+f!uI8f!uI8f!uI8f!uI8f!uI8f!uI8f!uI8f!uI5f!uI<!yk>iQ3xfh!yk6h!yk:g!ykCi!yk7i!ykEh!w28i!w28i!w28i!w28i!w28i!w28i!w28i!w25i!w2=!s]+j!u18j!u18j!u18j!u18j!u18j!u18j!u15j!u1:!y;>mQ3xfl!y;6l!y;:k!y;Cm!y;7m!y;El!vr8m!vr8m!vr8m!vr8m!vr8m!vr8m!vr5m!vr;!s[+n!tq8n!tq8n!tq8n!tq8n!tq8n!tq5n!tq8!xc>qQ3xfp!xc6p!xc:o!xcCq!xc7q!xcEp!vZ8q!vZ8q!vZ8q!vZ8q!vZ8q!vZ5q!vZ9!sY+r!tY8r!tY8r!tY8r!tY8r!tY5r!tY6!x3>uQ3xft!x36t!x3:s!x3Cu!x37u!x3Et!vB8u!vB8u!vB8u!vB8u!vB5u!vB7!sW+v!tA8v!tA8v!tA8v!tA5v!tA4!w[>yQ3xfx!w[6x!w[:w!w[Cy!w[7y!w[Ex!v&8y!v&8y!v&8y!v&5y!v&5!sU+z!t%8z!t%8z!t%5z!t%2!w'>}Q3xf|!w'6|!w':{!w'C}!w'7}!w'E|!uj8}!uj8}!uj5}!uj3!sS+~!si8~!si5~!si0!vS=p+01BQ3!s-$A!vY5!s=,!v\4p+01@!v_B!t+%!vb5!s>&!veB!tK&!ug5!u'&!uj2!s<&!um/!sW/C!sW8C!sW-!vDAF!vD&E!vD9E!vD=D!vDFF!vD:F!vDHE!uR8F!uR/40g01Kd!#hf/0O2S4<O1!sy$0Q40!tg$UQ1c!#n[%4<O2S4=O2Q1XQ4=!$?z%!#i2$f0Q1RO1!sY-U!sN%2U!sN&f1Q2X!sH0Y!sH&Y!sH'2Q2^!sH0_!sH&_!sH'3Q2d!sH0e!sH&e!sH'4Q2l!sH0m!sH&m!sH'5Q2s!sH0t!sH&t!sH'6Q2{!sH0|!sH&|!sH'7Q33!sH/34!sH%34!sH'8Q37!sH08!sH&8!sH'9Q3<!sH0!vx&3!vx'f:Q3A!sH0B!sH&B!sH';Q3F!sH0G!sH&G!sH'<Q3K!sH0L!sH&L!sH&g01LkS4>Q1<!z`&TO1!s3$!z:$!z7%WQ3zO2f0O3i221b!y9$2p+01QQ1IQ1`!s]$!sw%1S4?g01M!sq'O6!sp0VQ1PO2Q4?O3g01NRS4@g01O3S4Ag01P<S4B!zo&Vg01QCS4C!tO$g01RHS4DQ1@Q41Q1@Q2H!s/&3O!s/'R!s/'U!s/'X!s/'[!s/'^!s/'a!s/'d!s/'g!s/'j!s/'m!s/'p!s/'s!s/&!uj%!{C%Q42Q!#5T$S4E!#r{>g01ReS4F!s0$SmS4Gg01U1S4HO4S4IO3S4Jg01V6S4Kg01W?S4LQ!$;Q9!s%USO1S4MO1S4NO1S4OO1S4PO1S4QO1S4RO1S4!sI$TO1S4UO1S4VO1S4WO1S4XO1S4YO1S4ZO1S4[O1S4\O1S4]O1S4^O1S4_O1S4`O1S4aO1S4bO1S4cO1S4dO1S4eQ2IQ2SQ!uG%!s:%fO1S4gO4S4!#w,$AQ4KQ4eQ2V!sP-!sK$iO1S4jO4S4k!sP1Z!sP-!sK$lO1S4mO4S4n!sP1`!sP-!sK$oO1S4pO4S4q!sP1h!sP-!sK$rO1S4sO4S4t!sP1o!sP-!sK$uO1S4vO4S4w!sP1w!sP-!sK$xO1S4yO4S4z!sP1~!sP-!sK${O1S4|O4S4}!sP035!sP-!sK$~O1S50O4S51!sP19!sP-!sK$2O1S53O4S54!sP1>!sP,!sK%5O1S56O4S57!sP1C!sP-!sK$8O1S59O4S5:!sP1H!sP-!sK$;O1S5<O4S5=!sP%g01XHQ4gO1S5>Q42Q4A!|\$5?O3S5@O3S5AO3S5BO3S5CO3S5DO3S5EO3S5FO3S5GO3S5HO3S5IO3S5JO3S5Kg01YQS5L!#3V&!#zr'Q3OflQ4>!#3C%1@Q1A!s2%!#58$31zpB0123g01Z\S5M!$]|15N!#6K%!$_B-!s7%!sE$O!s4'q!$R7&!s+%S5Pg01[MS5QQ1EQ1^O2S5R!$S+&EO2S5S!sa'^O!$SE'_!sl3!#7r&!sY%UQ2;g01\5S5V!s}%f1O3pB0000i242Ha!uC$4S5WQ!sS$!sd'!s~/!sF$XQ!tg%2BO2S5YQ!t\+2B!t\+2C!t\3Z!s|&!tL%2B!tL,!tF'[!tF0!sh0!sF$\Q5M!$PD,jO2S5]!tt'f!w%3j!s1,k!tZ3^!u8'0O2S5_!u8-0!u8,1!s\3`!u810!u85a!u811!u83b!tF'6O2S5c!tF-6!tF,7!tF3d!tF16!tF5e!tF17O2S5f!tI1g!v[$!$_R/5hQ1zQ!zE+22!tG3i!t}&1uO2S5j!t},1u!z5,v!s\3k!t}01u!t}5l!yw1v!vE3mQ5Mp+01b!uA&n!sP%!s9$O2Q5f!s`'`p+01d!sL&o!tW3p!ui$K!ui0q!sa'!$mO+!}>,b!sh3rQ1@Q42g01\YS5sO1g01]ES5tQ!s3'eQ1@f1O2S5ug01^CS5vQ1@!sB$^aS5wg01_ES5x!s;'`0S5yg01`OS5zQ5zg01`oS5{g01aOS5|Q1@g01b:Q1@Q13O2S5}g01b]S5~Q5}O4g01cDS60O7g01cdQ!t$&Q5{O2S61g01dFf0f2g01e8S6!s-$RS63g01f2S64O2S65Q1AQ!s9%Rf0f2O2Q64O3dg01g>!tG$cf1O3O4S66i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x!#J;$8S67!#64'f0f0O3!xP$8S68f0Q3OO1i297__arith!sg$9i2:8__sat249!s8$:i2;!s8&50!s8$;i2<!s8'1!s8$<i2=!s8'2!s8$=i2>!s8'3!s8$>i2?!s8'4!s8$?i2@!s8'5!s8$@i2A!s8'6!s8$Ai2B!s8'7!s8$Bi2C!s8'8!s8$Ci2D!s8'!u&%Di2E!s8&6!u&%Ei2F!s8'!u&%Fi2G!s8'!u&%Gi2H!s8'!u&%HQ1`Q3O!$Z'$g01g]S69Q1jg01h:S6:!#C2$6;O2S6<O2S6=O2g01hZS6>Q3OQ6=g01i=S6?!#IO,OO2S6@Q1X!sH%O2S6AO2Q1TQ!s<+!$[C$!t9$!#6e$6BO2S6CO2S6D!t1$ihS6EQ6@Q6A!s+$Dg01jQS6F!s4$@Q62p-0Q6@O2O3g01k7S6G!xy$!t1$1@f0i2I1x!y=$I!s9%!{`%k\Q1Xf1f0O2O1i2J1y!sJ$J!sP%S6H!#=-$Q62!#<x$O2Q6=Q6Cg01l:S6I!t3'!s%/Y!t?$!t:'!s19Y!sS&!s~$g01l`S6J!td+mCS6KQ1Y!tg&4O2i2K1m!sc$Ki2L1n!s1$LQ1E!vX$!tk$1EO2Q6<Q6BQ!tf869!tfE!sJ$!tf+Q!ta'Q6KQ69!t\,!tW%!tR'jQ1j!tR'!x+$LQ6;!yM%mgg01nLS6M!tV-:Q6:!tN;M!tH':f0!$kG$!s>$2S!t2$LO<OBOBS6NO<O6Q5NQ5PQ5RQ5TQ5WQ5XQ5YQ5ZQ5[Q5\Q5]Q5^Q5_Q5`Q5aQ5bQ5cQ5dQ5eQ5gQ5hQ5iQ5jQ5kQ5lQ5mQ5nQ5pQ5qQ5r!#9~%!zE%O!#9~+6!#?W+6!#?W26P!#9~/6!#?W46Q!#9~/6!#?W26RQ1@Q42Q5sO1Q!#8C%Q5uQ!#82+nkS6S!#7'+yQ5z!s%${g01oOS6T!sB7Q5w!s=9!#8L$203S6U!wc$cO2S6Vg020VS6WQ5}O4Q60O7S6X!sk@Q5}g021=S6Yg021dS6Z!x3$!s|%EO2S6[Q1;O3S6\!sy+]O7S6^g022GS6_Q5zO1Q6^O8Q61Q6!#5e$!#5}$!s2%7!vd$8S6`!s{$!#3f%f0O2S6aQ1Xf0!#=-$6bO!$tk+f1O2S6c!~B$!sE&d!w<08S6ef0Q3OfOO!#5m$!#8U%!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$Hi2M!#6o&!#8a$Mi2N!s8'!ub%NO4O3O6O8Q3tQ5tQ1?O1S6fQ6f!uJ$AQ1>Q6fO1S6gg022iS6h!#Jf%WQ1IQ1Vg023jS6iQ!#WG$XQ!#WB~!#WBVV!#WB26j!#WB>Q4FO3Q4GQ4HO4S6kQ4eO2S6lQ2IO2O1Q2SO4g024oQ6f!x{%m!#c#%@g025QS6nf0O1Q6iQ6kQ4g!#c-$i2O2bs!yh$OO2eQ!#Z|+Q4IQ4hO4eQ4@Q4AQ4JQ4kQ5JQ!#No-!$B>%Q3Rfh!#No&!}s$!#No%R!#?b$0123!#4S}67Q!#@g$RO!#=z$!zy~Q1`Q3RQ6=O2Q6>!s1%Q!#=~/RO2S6oQ1X!sN'S6p!#=~%!s<+CO2S6qO2Q6EQ6oQ6p!s+$qQ6F!s/$o!#=^&oO2O3Q!#=Y2!#8}&XQ6H!wD%!#=,&R!#=,&Q!#8h~!w;%OQ6PQ6QQ6RQ6`Q!#3D$RfN!#3D~!#3D$!s+$M!s+$!#3+/!~|/6gQ!~o3Q6lQ2V!|:+Q!|-,Q!|%1j!|%%!{{<k!{{1nQ5I!{{0!$CF%Q3Ufd!{{'U!{{-U!{{~!{{6U!{{~!{{/U!{{,U!{{4UO2S6r!{e$!sN%S6s!{{&!s<+!{{$t!{{&rQ6s!s+$t!{{$r!s%$!{{%r!{{FU!sx$!{{%U!{{~!{{GUfM!{{~!{{fZ!{{Fm!{{Bn!{{1qQ5H!{{0!$D~%Q3Xf`!{{'X!{{-X!{{~!{{6X!{{~!{{/X!{{,X!{{4XO2S6u!{e$!sN%S6v!{{&!s<+!{{$w!{{&uQ6v!s+$w!{{$u!s%$!{{%u!{{F!sx%!{{%X!{{~!{{GXfL!{{~!{{f`!{{Fp!{{Bq!{{1tQ5G!{{0!$G6%Q3[f\!{{'[!{{-[!{{~!{{6[!{{~!{{/[!{{,[!{{4[O2S6x!{e$!sN%S6y!{{&!s<+!{{$z!{{&xQ6y!s+$z!{{$x!s%$!{{%x!{{F[!sx$!{{%[!{{~!{{G[fK!{{~!{{fh!{{Fs!{{Bt!{{1wQ5F!{{0!$Iv%Q3^fX!{{'^!{{-^!{{~!{{6^!{{~!{{/^!{{,^!{{4^O2S6{!{e$!sN%S6|!{{&!s<+!{{$}!{{&{Q6|!s+$}!{{${!s%$!{{%{!{{F^!sx$!{{%^!{{~!{{G^fJ!{{~!{{fo!{{Fv!{{Bw!{{1zQ5E!{{0!$M6%Q3afT!{{'a!{{-a!{{~!{{6a!{{~!{{/a!{{,a!{{4aO2S6~!{e$!sN%S70!{{&!s<+CO2S71!{{&~Q70!s+$1!{{$~!s%$!{{%~!{{Fa!sx$!{{%a!{{~!{{GafI!{{~!{{fw!{{Fy!{{Bz!{{1}Q5D!{{/!$P~&Q3dfP!{{'d!{{-d!{{~!{{6d!{{~!{{/d!{{,d!{{4dO2S7!$>@$!sN%S7!%aM%!s<,!{{$4!{{%72Q73!s+$4Q6F!s/$2!{{&72!{{Fd!sx$!{{%d!{{~!{{GdfH!{{~!{{f~!{{F|!{{B}!{{051Q5C!{{0!$UF%Q3gfL!{{'g!{{-g!{{~!{{6g!{{~!{{/g!{{,g!{{4gO2S75!{e$!sN%S76!{{&!s<+!{{$7!{{&5Q76!s+$7!{{$5Q75!{{'5!{{Fg!sx$!{{%g!{{~!{{GgfG!{{~!{{e35!{{E50!{{A51!{{14Q5B!{{0!$Z>%Q3jfH!{{'j!{{-j!{{~!{{6j!{{~!{{/j!{{,j!{{4jO2S78!{e$!sN%S79!{{&!s<+!{{$:!{{&8Q79!s+$:!{{$8Q78!{{'8!{{Fj!sx$!{{%j!{{~!{{GjfF!{{~!{{f9!{{F3!{{B4!{{17Q5A!{{0!$_Q%Q3mfD!{{'m!{{-m!{{~!{{6m!{{~!{{/m!{{,m!{{4mO2S7;!{e$!sN%S7<!{{&!s<+!{{$=!{{&;Q7<!s+$=!{{$;Q7;!{{';!{{Fm!sx$!{{%m!{{~!{{GmfE!{{~!{{f>!{{F6!{{B7!{{1:Q5@!{{0!$e0%Q3pf@!{{'p!{{-p!{{~!{{6p!{{~!{{/p!{{,p!{{4pO2S7>!{e$!sN%S7?!{{&!s<+!{{$@!{{&>Q7?!s+$@!{{$>Q7>!{{'>!{{Fp!sx$!{{%p!{{~!{{GpfD!{{~!{{fC!{{F9!{{B:!{{1=Q5?!{{0!$mo%Q3sf?!{{'s!{{-s!{{~!{{6s!{{~!{{/s!{{,s!{{4sO2S7A!{e$!sN%S7B!{{&!s<+!{{$C!{{&AQ7B!s+$C!{{$AQ7A!{{'A!{{Fs!sx$!{{%s!{{~!{{GsfC!{{~!{{fH!{{F<!{{B=!{{1!$c>'g026N!$xV%QO!&:o$<Q1Ig027YQ6iQ4IQ4gO2S7Dg0287Q1!&IR&!tc$1IQ7DO1O3!t?4>O4eg028U!tA%O2O6!s$=g0296S7E!sh/!$el%hQ5KO3S7FO4eQ!sH/!$px$!$@W82!$@E&2Y!s/'_!s/'e!s/'!$?y&2t!s/'|!$@&&4!s/'8!s/'=!s/'B!s/'G!s/'LQ!$pV@!$@:/Q7FO4g02:>!uT$!vR'WQ6kO3!uj&5>!s/'!$h@%Q!$hs'!$iN'!$j%'!$j\+!$k7'!$kj'!$lE'!$lx'!$mS'!$n-'!$na'h!$iA+!s$=S7Gf0O4!wO,WQ6kQ7G!wc0W!$E<@!wc~!wc7!$DwM!u?$g02;MS7H!{q'Bp+01YQ3|O2S7IQ1IQ2HO!%l_1!sI&zO2S7J!$y[+W!$J{$7KO1O3S7LQ2;O2p+01UQ7HQ!s6$f2Q1FO4O4!su,!t3%!$Hz'Y!$Hz~!$HzQ7K!$Hp,7M!vwLS7NQ4eO2!vV1!vI%6iQ7N!$q$&;O1S7OO1S7P!sT&2;O2O2S7QeQ7Qeg02;hS7RQ7N!v:&1g02=1S7S!$IQ$=QS7TO2S7Ug02>ZS7V!u-$TQ1EQ4eO!yR$7UQ!s=,OQ7PO4Q42Q7U!{b%S7WO3eQ7R!wGA!{,~!{,7!w4N!u'%7WO3Q7H!#={+2HO2S7XQ1XQ2HQ1_O2S7Y!$Rt%!$_],!zq%ZO2S7[!sB'!$Hy&!sB%\O2S7]!sB'!$@@&!sB%^O2S7_!sB'!$7_&!sB%`O2S7a!sB'!$-~&!sB%bO2S7c!sB'!#~E&!sB%dO2S7e!sB'!#ud&!sB%fO2S7g!sB&!#m''!sB%hO2S7i!sB'!#dJ&!sB%jO2S7k!sB'!#[i&!sB%lO2S7m!sB'!#S0&!sB%nO2S7o!sB'!#JO&!sB%pO2S7q!sB'!#An&!sB%rO2S7s!sB&!wV%!#3&$!v;'tO2S7!vN$7!%1Q$S7vO2S7w!{h$S7xO2S7yO2S7zO2S7{O2S7|O2S7}O2S7~O2S80O2S81O2S82O2S83O2S84O2S85O2Q7HQ7XQ7Y!#B<rMp+01!%4?$S86!uQ%!s9$!$p14!wB&8!$sa288!#B}$p-0Q!$^%?Q!$]|8Q!$]wX?:S89Q1@Q!s+%!$],%!&AV1!s%5!&[l,!s$/S8:O2!sk&2GO2S8;O3!s6'!$Qp%!$^z,g02?]S8<!tp7f3O6S8=O7S8>Q!$^B&!$_O?6VQ6Wg02@AQ1@Q5}Q8;O3S8?!t;&!$^|Bi2P4__p!$p>$P!wM&!zf&VQ1VQ8:!uJ$!u?$S8@f0O!%~'$8A!xO'Jf1!um&BO!$_0/!s+$Pf0Q1e!$uE'p+01cO!$mt$!#Le~!{Qq86Q!zh-!zks8=!{,WQ5}Q6YQ!$e/%[Q10Q1]O1O3S8C!xk&Q!y{:4O6O7O7S8D!yzI8?Q6YQ!s}+!yjC!yb%i2Q4__p!#K^$Q!vU,1Tf!%==$Xf0Q1_O2f2O2O2S8EQ1XQ8B!%'v2!y]&!s+$Qf0Q1dQ1UQ8@!$|0,S8F!yw2!$d|$!yw~O4Q7HQ7[Q85Q7HQ6@Q7Z!z3~!z0r6XQ8=O7!xl+6X!xBIS8G!#3%+6af1O2Q6c!ws5S8Hf0Q7ZQ3OfP!~L~!~L~!~L+!~It]!w?/]!w?KI!|M/6bO2Q6d!w?7Jf0Q6@!w?~!w?/!{l&]Q8!s/$6oQ7\!wS}Q8GQ!yo%\Q3RfO!yo~!yo~!yo%Q8IQ!wr%o!uB~!uB/!wr&_Q83!wr$rQ7^!wr~!wr+^Q3UfN!wr~!wr~!wr3r!uB~!uB/!wr&aQ82!wr$uQ7`!wr~!wr+`Q3XfM!wr~!wr~!wr3u!uB~!uB/!wr&cQ81!wr$xQ7b!wr~!wr+bQ3[fL!wr~!wr~!wr3x!uB~!uB/!wr&eQ80!wr${Q7d!wr~!wr+dQ3^fK!wr~!wr~!wr3{!uB~!uB/!wr&gQ7~!wr$~Q7f!wr~!wr+fQ3afJ!wr~!wr~!wr3~!uB~!uB/!wr&iQ7}!s/$2Q7h!wr~!wr+hQ3dfI!wr~!wr~!wr272!uB~!uB/!wr&kQ7|!s/$5Q7j!wr~!wr+jQ3gfH!wr~!wr~!wr35!uB~!uB/!wr&mQ7{!s/$8Q7l!wr~!wr+lQ3jfG!wr~!wr~!wr38!uB~!uB/!wr&oQ7z!s/$;Q7n!wr~!wr+nQ3mfF!wr~!wr~!wr3;!uB~!uB/!wr&qQ7y!s/$>Q7p!wr~!wr+pQ3pfE!wr~!wr~!wr3>!uB~!uB/!wr&sQ7x!s/$AQ7r!wr~!wr+rQ3sfD!wr~!wr~!wr3A!uB~!uB/!wr&wQ2;!s/$uQ7vg02@dp+01XO1g02B6!s2&O4!$-}%!s$=!#{z-g02CHS8K!$&x%Z!$/A~!$/ARt!$/A,8L!$'3KS8MQ4dO2S8N!%[L$8NQ1_O2!$&w'!#v_$8KQ8MQ4fO2S8O!sO&!$'2$!sO9iO2S8P!sO&P!sO>lO2S8Q!sO&Q!sO>oO2S8R!sO&R!sO>rO2S8S!sO&S!sO>uO2S8T!sO&T!sO>xO2S8!&5y%8U!sO>{O2S8V!sO&V!sO>~O2S8W!sO&W!sO=52O2S8X!sO&X!sO>5O2S8!&7K%8Y!sO>8O2S8Z!sO&Z!sO>;O2S8[!sO&[!sO=7OO2S8\!sO&\!sO'!$5O$!s$=S8]eQ8]eg02DMS8^!v6$1Q7SQ6MQ1@O2S8_Q7V!s4%Q4dQ1_!$5U$!s=0fQ27!s=6i!s=9l!s=9o!s=9r!s=9u!s=9x!s=9{!s=9~!s=852!s=95!s=98!s=9;!s=87O!s=&2Q8_O1S8`!#3&>O3S8aO2eQ8^!#5C@!$9=~!$9=5!#50MQ8aO2Q1FQ2;eQ2;eg02EWS8b!uF&[!%az~!%azW!}l%!#7m-c!ucN`!wt$!uTB!wt~!wt8!u7RQ7Hg02Fa!$HW%[!uC&\!wq~!wqYZ!wq4d!u`LS8eQ7Vg02GjS8fQ63g02I1!&6{&GO3S8gg02J8S8hO4S8iO4S8j!#@\%!#6w$3IO!&0e$VQ2H!$4f%k!ta%!#COp!$;e$!$;?&l!tM%!s9$!$;e4i!sL$!$;b2m!#D5$!$$R[!$99O!$;Q%8?!$:W%3HO2O3!$2PO!tw&!$8h+VQ8B!so%!$8fGe!#H{~!#H{xlQ!wl-!wo]!$7-J!wi'!$=z$nQ6WQ!%v>'!wjJ!$7418E!{s&8B!$=~%7!$6|B!$6k1e!$6k~!$6k'!#Ao'1VQ6iQ8e!%rU$8o!yv&!u<'o!u<,O2eg02JXS8pQ8eQ8gO2eQ63p-0g02K^Q8fQ63Q8iO3g02L;!#67'8eg02M@!sF-S8qO4Q!sm&qO2n010!s#$20101eQ8jeQ1!$Z{$M]S8r!sq-Q!#Bv$!sr$O2S8sQ8iQ42Q8s!#5R$tO4eQ!sX-!#7\?!#9y~!#9y6!#7?LQ8t!uu$Ngp,2fxQ2Eg02P4Q8`Q42Q7SQ7TQ7TO2O1!v/$TQ4g!s?$TO1O3!#8Z&Q42g02Q8O1O5S8uQ4XQ42Q63O1g02R>S8vQ7WQ8aQ8tp+01]!v=~!v=G!s/%!#7g$[!#:s1!s$?S8wQ4F!vX%Q3w!&_G%\Q3yg02SY!v9$!vB%LQ2L!vP01Q7Tg02TcQ4eg02UlQ2GO1O2!sW-N!sW,LQ2O!s40P!s40Q!s40R!s4,j!s/'m!s/&7P!sO,4!sy04!sy04!sy04R!s40S!s40T!s40U!s4,p!s/'s!s/'v!s/'y!s/'|!s/&50!s/'3!s/'6!s/'9!s/'<!t6-`!tD0a!s40b!s40cO1!z_,!s$aS8x!{@%W5S8yO1Q2KQ7!vd&!#Nf2!$Q9C!s%~!s%N2F!$Rh8!s${S8zO1!#Qy7!vP%!sE$1S8{!#R-7!s=8l!s=9o!s=9r!s=9u!s=9x!s=9{!s=9~!s=852!s=95!s=98!s=9;!s=87O!s=82L!s=9K!#45$!sB8M!s=9N!s=9!tF:P!s=9Q!s=9R!s=9S!v|9!to94!to94!to94!to94!to94!to94!to:T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=%!#ZKB!s$c!tF$fQ8gQ42Q8f!#@_&!#C{$8f!#A&$!s@%Q41Q7S!s%'T!#`9%|Q6MO2S8}Q7TO2S8~Q7VQ!s4$!s/$|Q6MQ7V!sV%!#RI$O4!$~Q$5<!um&!sYDC!sY+9!sYK>!sY+6!sYK9!sY+3!sYK5!sY+0!sYJ2~!sY'4|!sYKw!sY+y!sYKo!sY+v!sYKh!sY+s!sYK`!sY+p!sYKZ!sY+m!sYKV!sY+j!sYKI!sY+gO!#d#$~!#A@?9S90Q7GQ62Q7Sg02X<S91Q5t!%#=$2S92Q7VQ!s9,Q!sU$O4S93O2Q1AQ92g02YFQ2EQ!#Iq$64!#It&Q8vg02ZHQ3w!#Iw$g02[UQ1@Q8wO2Q8tO5Q!%$O&8Q93O3dQ65Q62!%-N$Q3wO1O2f4f3f2f1f0OL!'%&-g02\5S94!#N9%^!%,,~!%,,L!#Jz,\!#JzM!#^l095g02];Q90O1S96f0!$|q$40Q!&^~%2^@S97f0g02_Hg02`QQ7Wg02aZO2Q96O2O2Q8hO3S98!$}O%45!%%&%`f1O2O3!#V%,0!vk%b^S99!#R-%]Q95Q90O4!',/4^!#Lf%]!',/2!$~V$!u1$cc!u1&:O2O1g02dfS9;Q95!s_$g02en!sG&<O3!',`%!#p0$i2R1RpB012R!'1~1!xW+_!#dH~!#dHW]!xW]=Q!xM0!wu5a!wu8Q!wp+^Q9=!wp:_!wp&^!wp:=Q!wf%Q9;Q9=!ss&!wW3!wR%!'32@`!t7&_!'328_!'32<^O!'32D`!'329`!'32>!yJ2a!yJ~!yJY_!yJ]>!yJCc!yJB`Q9>!yJ:a!x9&`!yJ:>!yJ/>!ss&!yJ3!wA0b!wA~!wAY`!wA]?Q96f1!wA51Bf3f1O2!wG&d!wGBaQ9?!wG:b!wG&a!wG11!wG'?!wG/?!ss&!wG1!}cAd!t/&c!}c9c!}c=b!}cFd!}c:d!}c?!yB+d!yB~!yBYb!yB[Q96f3!y?86!y?-g!y?Bd!v7&e!v7~!v7Yc!|S]@!{a:e!zX&!'lp14!{a'@!{a/@!sP%!{a3!w557!w5-h!w5Be!w5&f!w5~!w5S5o!w'XA!w':f!w'&e!w'15!w''A!w'/A!sP%!w'0!#3d@h!t,&g!#3d8g!#3d<f!#3dEh!#3d9h!#3d>!x~29!x~-j!x~Bh!x~&i!x~~!x~S87!x~XB!x~:i!ww&!'p018!x~'B!x~/!w3&!x~1!vO/!%L/&j!#4^~!#4^Wh!#4^\C!vY:j!vY&i!vY19!vY'C!vY/!y^&!vY-!|WAl!t'&k!|W9k!|W=j!|WFl!|W:l!#==?!xT'k!xT&l!xT~!xTYj!#=E\!xQ8m!wL&!'ry1<!%T\/m!u}~!u}Yk!{S]D!zs/D!ur%!zs0!vA3n!vA&m!sH$S9!sC+f=Q1IQ3OO1S9F!sH,O3S9G!%gB'!su%!s[3!vy+n!vy~!vyYl!vy]H!&yk$!vy%H!yP&2Q8y!}g$!v~;o!v~&n!v~&I!vI+>Q!vv%!s@%!#:e&ef0O1Q9Gg02g2S9JQ1<Q9FQ1<!t%420!t%&o!t%&K!t%+?f0!s?,O!%p$$2f0Q3Ng02gNS9LQ3NO1S9MO6!x2'!tg/!#4S$!tg'g02hU!#5B<21!tV%20!#5B7!s=&!#5B7o!#5BD21Q48O2S9N!#5E321Q4:O2S9O!#5H4f?Q7H!uQ'!v7-!uQ&o!tb41Bf?!%aE$9P!tl&nO1O3S9Q!sK3|O2Q3}O3S9R!u+$0Q!+M&-Af1O2Q!+Lo+!#?~$S9S!sm2!uL%T!uA&0!s6&UO3S9V!sN0!uY$W!sN,!s6$XO3S9YO2S9ZO2S9[O2S9\O2g02hoS9]Q16!y^$16f1!'_D%AQ16f2O1f1!#V{$A!}I$Tf3f2O2!s/%1O2O3S9^!u/%!sI,2!uI$!s/$0!#9m'6f3O1!sA$!u_&S9_Q9^!sB&4O1!t$$!sB&g02iM!#g+%3f0n20!$71&12!s-%0i2S2b!x+%Si2T2b!%R:$T!s+$LQ!uJ49_!vx$S!s+$T!s+$Lf0Q1;Q1C!s+$!$'Z11!,2_,!s5+!+i[$b!$%:?9`!+Pv$9aQ1IQ9`O1S9b!%u`%9`O!,,$&!'hR$9a!vH$!s1$bO2O3dO4i2U1!%sT$US9c!xJ'!ts$!t&$Q1G!s2%O2dO3Q9bO3S9dQ!~Z&a!~Z82!~@$21!}%1A!}%&!s=%S9e!~Z'Q9cQ9!&}c$<Q9b!sy83!sy%2!sy1B!sy&2!#3R02Q9af0!#3D'!th/Q9a!ti-9eO3f0i2V3Hms!u{$V!v%%Q9bf0O!$@y$UQ7HQ9QQ9!&m\$<!{S+3zO!#md$AQ1<f0!#3=-!tW%p+01kQ9Pf7Q3zQ62Q63Q9!s2$4!+Y?1|!s/'P!s/'!+YH'!+YZ'!+YQF!+Y?'!+YQ'!+Yc'!+YQ-!#9P?S9f!#4]%6!up$RQ9[g02j1S9g!~W+1HQ40eS9hO2S9i!#<F-20!#<F~!#<FWn!#<FZg02jOS9jQ8xQ9h!v2$1Q1IQ8kO1S9kf;Q9hO1!#s[%9k!vQ$!|P%9iQ9kO3!{;'k!y>/3}!y7'g02kT!tv$<Q1I!t$%!'TJ+!}|%1<!#5H&I!$P]x2<!v=%!$PZ&2<!$PZ32>!sI$S9l!$P]0!$mi%1!$Kf?!$KD@nQ!'Tr%!%\K$!$K4?!v,$A!s+$VQ1Jf0!$Hf%G!'pl$!$Jz$f0!+c],!sd$!$Jc~8Q1Bf@Q3|!tQ$6i2W2Q!&+'$W!|K$SQ9Z!#<s&|Q1A!~U%!#fe$!s6+V!s62S!s62Y!s62\!s62_!s62b!s62k!s62h!s62e!s62n!s62q!s62Pf1O3g02l1S9m!#@k+!s$1Q!#>e'Bf!s5$!'{t,2O2O3f0!v-,2O3Q9J!s3%Q!#z%$!sb%Df0O2Q4<!|@&0Q!#42'CQ3MO2S9n!#4'/4!#4'~!#4'V22!#PE\jQ8x!u\$!#IP$Ff?Q3M!#3v+F!#3v-nQ9F!vc%!#Hb'!vc+E!vI&o!&9@'!#H>$Q9M!'yW,fD!sM$Q3N!#4f'3N!#4f/N!#=H'!tP%3NO2Q!s|$6i2X1Q!{^$X!s+%f3!#</$012U!#AP$!{U-2!{U2!s61Y!s62\!s62_!s62b!s62k!s62h!s62e!s62n!s62q!s62P!z]%!{P>!uQ-3!uQ2!s61Y!s62\!s62_!s62b!s62k!s62h!s62e!s62n!s62q!s62P!s6$!uQ;Q!}=-4!}y24!}y1Vf4!}y,VQ!}y/F!}y<EQ3VO2S9p!}y06!}y~!}yY4!}ycV!vn$1Q1IQ3XO1S9qfAQ3V!~%,q!~%/pQ9q!~%,q!~%0G!vQ&r!~%1WQ9LQ3W!++_/fF!sR$Q3W!~-,W!~-0W!~-3WO2Q!t%$6!~%05!~%<S!xe$!{F/!s61\!s62_!s62b!s62k!s62h!s62e!s62n!s62q!s62P!zU%!{F<!u?-5!u?2!s61\!s62_!s62b!s62k!s62h!s62e!s62n!s62q!s62P!s6$!u?9Q!|y-6!}]26!}]1Sf6!}],SQ!}]/H!}]<GQ3SO2S9s!}]08!}]~!}]Y6!}]cS!vn$!}]%UO1S9tfCQ3S!}],t!}]/sQ9t!}],t!}]0I!vQ&u!}]1T!}]$!+7>0fH!sR$Q3T!}],T!}]0T!}]3TO2Q!t%$!}]17!}]<Y!xe$!{4/!s61_!s62b!s62k!s62h!s62e!s62n!s62q!s62P!zE%!{4:!u,-7!u,2!s61_!s62b!s62k!s62h!s62e!s62n!s62q!s62P!s6$!u,7Q!|U-8!}928!}91Yf8!}9,YQ!}9/J!}9<IQ3YO2S9v!}90:!}9~!}9Y8!}9cYO!}9,[O1S9wfEQ3Y!}9,w!}9/vQ9w!}9,w!}90K!vQ&x!}91Z!}9$Z!}91J!sR$Q3Z!}9,Z!}90Z!}93ZO2Q!t%$!}919!}9<\!xe$!zz/!s61b!s62k!s62h!s62e!s62n!s62q!s62P!z5%!zz8!ts-9!ts2!s61b!s62k!s62h!s62e!s62n!s62q!s62P!s6$!ts5Q!|1-:!|m2:!|m1\f:!|m,\Q!|m/L!|m<KQ3\O2S9y!|m0<!|m~!|mY:!|mc\!|m-^O1S9zfGQ3\!|m,z!|m/yQ9z!|m,z!|m0M!vQ&{!|m1]!|m$]!|m1L!sR$Q3]!|m,]!|m0]!|m3]O2Q!t%$!|m1;!|m<_!xe$!zh/!s61k!s62h!s62e!s62n!s62q!s62P!y}%m!|[>_f;!ta2!s61k!s62h!s62e!s62n!s62q!s62P!s6$!ta3Q!{e-<!|I2<!|I1_f<!|I,_Q!|I/N!|I<MQ3_O2S9|!|I0>!|I~!|IY<!|Ic_!|I-aO1S9}fIQ3_!|I,}!|I/|Q9}!|I,}!|I0O!vQ&~!|I1`!|I$`!|I1N!sR$Q3`!|I,`!|I0`!|I3`O2Q!t%$!|I1=!|I<b!xe$!zV/!s61h!s62e!s62n!s62q!s62P!ym%m!|7<bf=!tO2!s61h!s62e!s62n!s62q!s62P!s6$!tO1!w$-f>!{}2>!{}1bf>!{},bQ!{}/P!{}<OQ3bO2S:0!{}0@!{}~!{}S9l!{s^b!{s-dO1S:1fKQ3b!{s+:1!{s-:0Q:1!{s+:!+]v/fQ!vG&2!{s1c!{s$c!{s1P!sR$Q3c!{s,c!{s0c!{s3cO2Q!t%$!{s1?!{s<k!x[$!z:/!s61e!s62n!s62q!s62P!yS%m!{a:kf?!t=2!s61e!s62n!s62q!s62P!s6$!t=/!v\-f@!{O2@!{O1kf@!{O,k!{O0R!{O<QQ3kO2S:3!{O0B!#8N~!#8NW@!#8Nbk!{Y-mO1S:4fMQ3k!{Y,4!{Y/3Q:4!{Y,4!{Y0S!vQ&5!{Y1l!{Y$l!{Y1R!sR$Q3l!{Y,l!{Y0l!{Y3lO2Q:5!{Y4A!{Y<h!xe$!z2/!s61n!s62q!s62P!yM%m!{G8hfA!t'2!s61n!s62q!s62P!s6$!t',!zQ/B!{52B!{51hfB!{5,h!{50T!{5<SQ3hO2S:6!{50D!{5~!{5YB!{5c!$$\,3jO1S:7fOQ3!$$\+:7!{5/6Q:7!{5,7!{50U!vQ&8!{51i!{5$i!{51T!sR$Q3i!{5,i!{50i!{53iO2Q!t%$!{51C!{5<e!xe$!yx/!s61q!s62P!y=%m!z{6efC!sq2!s61q!s62P!s6$!sq'!z,/D!zi2D!zi1efD!zi,e!zi0V!zi<UQ3eO2S:9!zi0F!zi~!ziYD!zice!zi-gO1S::fQQ3e!zi,:!zi/9Q::!zi,:!zi0W!vQ&;!zi1f!zi$f!zi1V!sR$Q3f!zi,f!zi0f!zi3fO2Q:;!zi4E!zi<n!xe$!yf/!s61P!y,%m!zW4nfE!s_2!s61P!s6$!s_%!ya/F!zE2F!zE1nfF!zE,n!zE0X!zE<WQ3nO2S:!$Q-/2H!zE~!zEYF!zEcn!zE-pO1S:=fSQ3n!zE,=!zE/!s6$!zE+=!zE0Y!vQ&>!zE1o!zE$o!zE1X!sR$Q3o!zE,o!zE0o!zE3oO2Q!t%$!zE1G!zE<q!xe$!yT/F!yT-!sM-G!sM2G!sM&!y=/H!yy2H!yy1qfH!yy,q!yy0Z!yy<YQ3qO2S:?!yy0J!yy~!yyYH!yycq!yy-sO1S:@fUQ3q!yy,@!yy/?Q:@!yy,@!yy0[!vQ&A!yy1r!yy$r!yy1Z!sR$Q3r!yy,r!yy0r!yy3rO2Q:A!yy4I!yy<P!xe%m!yg0PfI!s;$!xq/J!yU2J!yU1PfJ!yU,P!yU0\!yU<[Q3PO2S:B!yU0L!yU~!yUYJ!yUcP!yU-RO1S:CfWQ3P!yU,C!yU/BQ:C!yU,C!yU0]!vQ&D!yU1Q!yU$Q!yU1\!sR$Q3Q!yU,Q!yU0Q!yU3QO2Q!t%$!yU1K!yU29m!y30\fL!y32L!y3%!%d$'0i2Y2Hr!si$Yf0O1!$T9,2110!s3&!sF?1!sF31!sF~!sF~!sF~!sFj!s+$0Q7HQ9VQ9Y!$LX&U!yQ/9!$>p29UO2Q9Tf7Q48Q!$Ro'48Q!$Q&,!so&X!so0O!so3XO2Q9Wf7Q4:!so-:!so-!&8C-!z`$Vi2Z4__rc!s4$Z!sv$Vi2[4Hinv!s4$[!+mS$n21!um%1012!uv&!sF$Ui2\3Hf!z`%\!sSE]3H!-'f%]!sSC!s+$1!sL'0!sL-12I!|%$^1e!u/$^i2_4Hsok!s4$_i2`3Hfb!s3$`i2a3Hv!s3%ai2b5Hpin!$X$$bi2c4Hsc!+vy$ci2d3Hs!v%%di2e4G10'!s4$ei2f3B2!+x#$fi2g3B!$NE%gi2h3B!$NX%hi2i3B2!vy%ii2j3B2!%vi$ji2k3B2!$Lu$ki2l3B2!$NH$li2m3B2!tQ%mi2n3B1!$N\$ni2o3B1!+y2$oi2p2B!s?%pi2q2B!s>%qi2r2B!sq%ri2s3Hrr!s3$si2t4F15!$`0$ti2u4F16!vx%u!wmEv4F16!%tz$v!sTEw4F17!#5>$w!sTEx4F184!s4$x!sTEy4F19!u<%y!sTEz4F2!s4&z!sTE{4F20!u\%{!sTE|4F21!u\%|!sTE}4F22!u\%}!sTE~4F23!u\%~!sTD304F24!s4$30!sTE14F24!u\$31!sT?2!sT$23CS!|<$32i335Csp4!{^$33i343CPW!s3$4i353CI!s3%5i363CIP!s3$6i373CS!s@%7i383CS!s@%8i393CSI!s3$9i3:3CZ!sM%:i3;3CZO!s3$;i3<3CZ!sM%<i3=3CZS!s3$=i3>3Cf!sZ%>i3?3Cf!t%%?i3@3Cf!sZ%@i3A3Cf!sZ%Ai3B3CfZ!s3$Bi3C3Co!sg%Ci3D3Co!sg%Di3E3Co!sg%Ei3F3Co!sg%Fi3G3Co!sg%Gi3H7Cnofast!s7$Hi3I6Chooks!s6$Ii3J5CTOT!vn$3Ji3K6Cflush!s6$Ki3L3CWB!s3$Li3M3CP!sP%Mi3N3CI!s3%Ni3O2C!tN%Oi3P3CZ!tu%Pi3Q3Csp!s3$Qi3R4Cre!tX%Ri3S3G1!y+%Si3T2G!yf$3Ti3U2HF!s2$Ui3V2rc!s2$Vi3W1M!s1$W!yA$Ro").
Qed.
End Call.
End FXG.
End Infl6A.

