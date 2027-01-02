(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib Require Import Tac Bytes ITree Nodes SysStep FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Lib Require Import Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.Gz Require Import GzWrite.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzH Require Import GzioDecode GzioHarness MuslSeal HarnessPro HarnessDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit.GzH Require Import HarnessKit.
Import ITree.Exc.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_HarnessCase () := KReplay.lz_vm "#$\+C99OSSVerify6Proofs4zlib;gzio_fuzzer3libDplain_halts_any_exit2Gz;GzContracts<gzflush_stmt!t#`3Lib5Image5psegs!tto7!sZ$pcI47Corelib4Init9Datatypes3nat00I45stdpp9bitvector;definitions2bv00K!sh+7Numbers7BinNums1N02!sD=8positive!sKI3!tx<6option00I!tX=Z!sD/!sf24list00I!v|b6GzDefs4gzst00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!uuG1!u525Peano2le!wG/!x172!sEA!s~4Logic2eq00C56Stdlib6ZArith6BinInt1Z6modulo!xg>Z02!{`aGzH;HarnessDefs6hworldK!x1A2!||d2FP4frm0!u3p5croom!w-83and!x/>!uM%1!zx=prod00!~vo5ownedC!~U@7Z_to_bv!y7<3ad!siB;bv_unsigned!y^@3!uSo3gzf!#6Comode_ok!szo6api!syc!|M5cells!|,d3Mem8bytes_at!ukc5GzRel8gz_!sx$!{K,5Lists7ListDef6Forall!#4==2le!yY@1!s`>!u<d!#8D&zlen!{v=pow!t7`4Spec5Monad5implM!~q=bool0!#4ocM9M!yV&P8run_op_p!u8k1MC!#:1;fstI!{`c:GzioDecode3gop!v'e!sx/;dec_op_body!}Zp7at_joi!y[>sub!vW=snd!~=d6MState2MS!sqd5Frame3mkR!#?+<of_n!#3Ma!vc32jt!#<;;!#DU&!#>d`6Common8PropExec7seg_rom!|'k9!~=$_ev!#JYd4Exec3!spg8StepFast;sf_evt_step!#8NeOps5gbi!zyb2Gz7GzWrite7!#N:%!tji4gre!yf=!#B[$1K!#70@2K!#MXC1!#Aa@D!#BL%_obligation_1K!#J}?5Instr5instr05!sRG;branch_con!uJ$!#L'F4tree02!sSO1!}TD1!#MOH6bv_eqbK!#L':!sm<?!s<2>!s}$!sE+:fetch_word!shZ8is_ecallI!wiM!#P<B!#9q$C:d!s-$_any!~1m8sf_cong!xc<!ufB>machine_result01I!snY=!sn'state!v1C3Sem2w0!|HA6bv_add!yhI4sex!#6$m<sf_!|b&pc!#3&A1C!{,78eq_ind_r!#:No6!v1$i!vWA9bv_!#NZ$!#9{dStepD!#OQ&_!#4z&!w]D3Sem5alu64!#5AGaluop01!vIp8alu!vK$!#6kM8!}OuT!#>Gh8evt_doneC4!#Bo%9micromega;ZifyClasses;rew_iff_rev!sQB5mkrel!z{9!sh%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!sKB7!uv&!#F624Znat5Nat2Z6inj_le!sH>9is_nonneg!t<69SatDivModCZ_mod!sP&!sW'!#GV:>pow_po!t#'!#\>74True!#S1=:pow!sf9!#4B+:comparison!sp>7!sL%eI!uV5:ZM!vw,!s\$!zs$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#Se<uni!t\?4ki!#Aw$!tXK!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!t^G4K!v<A1!v{<8B!um&C!yL@CZ!sT$Checker_sound!sXA=!sX0C!y`<4find!#SK;6length!#5#76!#<|$C:!#QdiCase4Case8c10_tail!|+@1!{fF5!xPI3!sMI5!u}89False_!|15!sE%5!sE$!#iH3!#4K-!y4,!#`v$4List:!#`s$_inv!sE7?!sE,!vI$!#;Xc3Arr9u8ro_rea!#@sd3Mem2wa!u179nth_error!#XW<to_nat!#K6Y=ov!u;$!#dt$!#:2=8inj_succ!yaF8!#\t<eqb!vNd!#\W%A!#DE'lit_wrap!vB=eqb_eq!tHaGzH:!}5&Kit:zlen_cons!#gG<9mod_smal!}T7!#;-:2!|oD5Psatz06!sOK4!#7;=3Pol!#8'E!sp&2!u>N1!#4@?!#:4E7!z$F3!#3m73not!#?a<eqb_neq!#O>Izext!#L]@:bv_extract!#m_=N!#VSL6BvBase@le!}L%_to!#VQ$!#3of3zxb!sohAzext!uo'!tw$!#MUo9b_add!#S\tload_goal!#NUM6!sRHmsize!#PSa!t}0?sf_install!u,$I!#RQC4core00K!sOJ!#^lI9bvmap_se!wQn7s!#OG&!#Wb9trans!wjN3!tjqbtgt!#8}n6zxb_wz!syd!#nm-9case!$86d!$#$1;gzputc!s~h!#jw&6!sz%!#>U<ltb!#GBt7c0!#Cvd!v<2@gzsetparams!vAp;!t#-!v%w9!#JD%!|_E!#l;/2!#L];4neg!#9@d7ZBridgeBinr64_!#CY-!t&l6zr!sv$!#K97proj!#Js+4Bool!s'$=negb_true_iff!sG6>!sG$f!#L?$f!$27o<zrd_keep_law!t#ri!t#x!#3;$!{xf!z|$Gzio!{$&:h_vla_openK!s~o8vla_init!$>ie!$'f,!s}$peek!#68ps!trpupto_nul!wop;!wo%close!#4nv1!#7q$!#98:4la!#~Fa!#oQ6n!#l+I!#mV$:!tNp!#mV$ndi!xje!#?m+8sz_fac!ygg!$7G&ro8zxb!#Iwd!#3X1=gzfwrite!$R#h!#o'+ste!#V#<3mul!}qk8!u8'!#]e73and!$#N[>ms_svc_pending!#{zY!#|j20!t\Z4!$1Fc!#Zt,;lift!t`&!szk:interp_eff!#y,D4exec!tHk8step_gen!#5iv2_tail".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Section Case.
Context {St ptr DS IS Cl : Type}.
Variable gops : gz_ops (M St) ptr DS IS.
Variable hops : h_ops (M St).
Variable gfuel : nat.
Variable addr : ptr -> Z.
Variable stack_of : gz_fn -> Z.
Variable GZ_STACK : Z.
Hypothesis STK : forall f, 0 <= stack_of f <= GZ_STACK.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Hypothesis LAWS : env_laws psegs addr env frame client.
(** HarnessPro's L_fclient and L_csub. *)
Hypothesis L_fclient : forall c s s' m m' sp X a n,
  frame c s s' m m' sp X -> client c s sp a n -> (forall x, a <= x < a + n -> outside X x) ->
  agree_on m m' a n /\ client c s' sp a n.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis GBIND : forall A B (m : M St A) (f : A -> M St B), gbind gops m f = mbind m f.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.
(** A stack cell's bytes come in through [h_vla_open] (HarnessPro's VLA_OPEN and VLA_CLOSE). *)
Hypothesis VLA_OPEN : forall B i (k : list Z -> M St B) s Q ms A bs,
  bytes_at psegs (ms_mem ms) A (gz_bytes bs) -> vla_ok i bs -> implM psegs (k bs) s Q ms ->
  implM psegs (gbind gops (h_vla_open hops i) k) s Q ms.
Hypothesis VLA_CLOSE : forall B (k : unit -> M St B) s Q ms,
  implM psegs (k tt) s Q ms -> implM psegs (gbind gops (h_vla_close hops) k) s Q ms.
Local Notation G := (gzst ptr DS IS).
Local Notation gzf := (gzf psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation owned := (owned dblocks iblocks).
Local Notation hworld := (hworld addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client).
Local Notation at_join := (at_join addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client).

(** The kit, at this section's variables. *)
Let igb := @HarnessKit.igb St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let pure_call := @HarnessKit.pure_call St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let gz_room_mono := @HarnessKit.gz_room_mono St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let room_k := @HarnessKit.room_k St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let room_0 := @HarnessKit.room_0 St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let frame_carry0 := @HarnessKit.frame_carry0 St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hw_call := @HarnessKit.hw_call St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let join_gen := @HarnessKit.join_gen St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let join_stop := @HarnessKit.join_stop St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let join_after := @HarnessKit.join_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let gzf_after := @HarnessKit.gzf_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let gzf_local := @HarnessKit.gzf_local St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let live_after := @HarnessKit.live_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hw_mode := @HarnessKit.hw_mode St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hw_api := @HarnessKit.hw_api St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let mode_after := @HarnessKit.mode_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let room_after := @HarnessKit.room_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hroom_after := @HarnessKit.hroom_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hw_call_pre := @HarnessKit.hw_call_pre St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let join_same := @HarnessKit.join_same St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.

(** The temp file's fd facts, read off any env (the instance's env carries them for every fd): the write calls
    take [wr_okf], gzclose also the read side. *)
Variable wr_ok : St -> Z -> Prop.
Variable rd_eof : St -> Z -> Prop.
Hypothesis L_rd_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> rd_eof s fd.
Hypothesis L_wr_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> wr_ok s fd.

Lemma env_wr_okf : forall c s m O sp tp lo (f : option G), env c s m O sp tp lo -> wr_okf wr_ok s f.
Proof. intros c s m O sp tp lo f E g _ _. exact (L_wr_env _ _ _ _ _ _ _ _ E). Qed.

Lemma env_rd_ok : forall c s m O sp tp lo (f : option G), env c s m O sp tp lo ->
  forall g, f = Some g -> g_mode g = GZ_READ -> rd_eof s (g_fd g).
Proof. intros c s m O sp tp lo f E g _ _. exact (L_rd_env _ _ _ _ _ _ _ _ E). Qed.

(** Case 5, gztell(file): the model is pure ([GTell] is [ret]). *)
Lemma case5 :
  gztell_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 5.
Proof.
  intros GZTELL.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGztell HW) as (ENV & GZF & STKB & AL).
  change (wz (jt 5)) with (wz 93204).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply pure_call; [eapply (GZTELL r file (room_0 _ _ ROOM) (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW));
                     [exact ENV | split; [exact GZF | reflexivity]
                                                                | exact STKB | exact AL | exact FRM] |].
  intros ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & (A0 & RNG & GZF')).
  subst ms'.
  replace (ret_pc (wz 93212)) with (wz 93212) by (apply bv_eq; vm_compute; reflexivity).
  rewrite GRET. apply implM_ret.
  step. apply evt_done.
  replace (dp + zlen (b :: d') - zlen d') with (dp + 1) by (rewrite zlen_cons1; lia).
  eapply join_after; [exact HW | exact FRAME' | exact ENV' | exact GZF' | eapply hw_mode; exact HW
                     | eapply hw_api; exact HW | exact FRM'
                     | exact (room_k _ _ ROOM)].
Qed.

(** Case 14, gzeof(file): pure as well. *)
Lemma case14 :
  gzeof_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 14.
Proof.
  intros GZEOF.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzeof HW) as (ENV & GZF & STKB & AL).
  change (wz (jt 14)) with (wz 92736).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply pure_call; [eapply (GZEOF r file (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW));
                     [exact ENV | split; [exact GZF | reflexivity]
                                            | exact STKB | exact AL | exact FRM] |].
  intros ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & (A0 & RNG & GZF')).
  subst ms'.
  replace (ret_pc (wz 92744)) with (wz 92744) by (apply bv_eq; vm_compute; reflexivity).
  rewrite GRET. apply implM_ret.
  step. apply evt_done.
  replace (dp + zlen (b :: d') - zlen d') with (dp + 1) by (rewrite zlen_cons1; lia).
  eapply join_after; [exact HW | exact FRAME' | exact ENV' | exact GZF' | eapply hw_mode; exact HW
                     | eapply hw_api; exact HW | exact FRM'
                     | exact (room_k _ _ ROOM)].
Qed.

(** Case 12, gzoffset(file): lseek(fd, 0, SEEK_CUR) in the model, its result dropped. *)
Lemma case12 :
  gzoffset_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 12.
Proof.
  intros GZOFF.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzoffset HW) as (ENV & GZF & STKB & AL).
  change (wz (jt 12)) with (wz 92988).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply igb; [eapply (GZOFF r file (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW)); [exact ENV | split; [exact GZF | reflexivity]
                                      | exact STKB | exact AL | exact FRM] |].
  intros x s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & (A0 & RNG & GZF')).
  subst ms'.
  replace (ret_pc (wz 92996)) with (wz 92996) by (apply bv_eq; vm_compute; reflexivity).
  rewrite GRET. apply implM_ret.
  step. apply evt_done.
  replace (dp + zlen (b :: d') - zlen d') with (dp + 1) by (rewrite zlen_cons1; lia).
  eapply join_after; [exact HW | exact FRAME' | exact ENV' | exact GZF' | eapply hw_mode; exact HW
                     | eapply hw_api; exact HW | exact FRM'
                     | exact (room_k _ _ ROOM)].
Qed.

(** Case 18, gzclearerr(file): the handle after it. *)
Lemma case18 :
  gzclearerr_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 18.
Proof.
  intros GZCLR.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzclearerr HW) as (ENV & GZF & STKB & AL).
  change (wz (jt 18)) with (wz 93256).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply igb; [eapply (GZCLR r file (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW));
               [exact ENV | split; [exact GZF | reflexivity]
                                      | exact STKB | exact AL | exact FRM] |].
  intros r' s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & (GZF' & STEP' & API')).
  subst ms'.
  replace (ret_pc (wz 93264)) with (wz 93264) by (apply bv_eq; vm_compute; reflexivity).
  rewrite GRET. apply implM_ret.
  step. apply evt_done.
  replace (dp + zlen (b :: d') - zlen d') with (dp + 1) by (rewrite zlen_cons1; lia).
  eapply join_after; [exact HW | exact FRAME' | exact ENV' | exact GZF'
                     | exact (mode_after _ _ _ _ _ _ _ _ GZF GZF' STEP' (hw_mode _ _ _ _ _ _ _ _ _ _ _ _ _ HW))
                     | exact API' | exact FRM' | exact (hroom_after _ _ _ _ _ _ _ _ _ GZF GZF' STEP'
                                             ltac:(split; [lia | apply Z.pow_nonneg; lia]) ROOM)].
Qed.

(** Cases 22-24: zlibVersion(), zlibCompileFlags(), get_crc_table(), leaf functions the case runs through. *)
Lemma case22 :
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 22.
Proof.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  change (wz (jt 22)) with (wz 93308).
  rewrite GRET. apply implM_ret.
  do 5 step. apply evt_done.
  eapply join_same; [exact HW | exact FRM | exact ROOM].
Qed.

Lemma case23 :
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 23.
Proof.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  change (wz (jt 23)) with (wz 93348).
  rewrite GRET. apply implM_ret.
  do 4 step. apply evt_done.
  eapply join_same; [exact HW | exact FRM | exact ROOM].
Qed.

Lemma case24 :
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 24.
Proof.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  change (wz (jt 24)) with (wz 93048).
  rewrite GRET. apply implM_ret.
  do 5 step. apply evt_done.
  eapply join_same; [exact HW | exact FRM | exact ROOM].
Qed.

(** Case 13, gzrewind(file), its result dropped. *)
Lemma case13 :
  gzrewind_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 13.
Proof.
  intros GZRW.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzrewind HW) as (ENV & GZF & STKB & AL).
  change (wz (jt 13)) with (wz 93232).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply igb; [eapply (GZRW r file (room_0 _ _ ROOM) (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW));
               [exact ENV | split; [exact GZF | reflexivity]
                                                      | exact STKB | exact AL | exact FRM] |].
  intros [r' rr] s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & (RES' & RNG' & STEP' & API')).
  subst ms'. cbn [fst snd] in ENV', RES', STEP'.
  pose proof (gzf_after _ _ _ _ _ _ (r', rr) _ _ GZF RES' STEP') as GZF'. cbn [fst] in GZF'.
  replace (ret_pc (wz 93240)) with (wz 93240) by (apply bv_eq; vm_compute; reflexivity).
  cbv beta iota. rewrite GRET. apply implM_ret.
  step. apply evt_done.
  replace (dp + zlen (b :: d') - zlen d') with (dp + 1) by (rewrite zlen_cons1; lia).
  eapply join_after; [exact HW | exact FRAME' | exact ENV' | exact GZF'
                     | exact (mode_after _ _ _ _ _ _ _ _ GZF GZF' STEP' (hw_mode _ _ _ _ _ _ _ _ _ _ _ _ _ HW))
                     | exact API' | exact FRM' | exact (hroom_after _ _ _ _ _ _ _ _ _ GZF GZF' STEP'
                                             ltac:(split; [lia | apply Z.pow_nonneg; lia]) ROOM)].
Qed.

(** Case 21, gzclose(file); file = NULL. *)
Lemma case21 :
  gzclose_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok rd_eof ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 21.
Proof.
  intros GZCL.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzclose HW) as (ENV & GZF & STKB & AL).
  change (wz (jt 21)) with (wz 93216).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply igb; [eapply (GZCL r file (room_0 _ _ ROOM) (hw_mode _ _ _ _ _ _ _ _ _ _ _ _ _ HW)
                     (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW));
               [ exact ENV
               | split; [split; [exact GZF | reflexivity] |];
                 split; [exact (env_rd_ok _ _ _ _ _ _ _ _ ENV) | exact (env_wr_okf _ _ _ _ _ _ _ _ ENV)]
               | exact STKB | exact AL | exact FRM ] |].
  intros [r' rr] s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & (RES' & RNG' & NONE')).
  subst ms'. cbn [fst snd] in ENV', NONE'. subst r'.
  replace (ret_pc (wz 93224)) with (wz 93224) by (apply bv_eq; vm_compute; reflexivity).
  cbv beta iota. rewrite GRET. apply implM_ret.
  do 2 step. apply evt_done.
  replace (dp + zlen (b :: d') - zlen d') with (dp + zlen [b]) by (unfold zlen; cbn [length]; lia).
  eapply (join_gen k c s0st m00 lo sp0 gp tp rsav s m r file dp [b] d' s' m' None 0);
    [exact HW | exact FRAME' | exact ENV' | split; [reflexivity | intros g HH; discriminate HH]
    | intros g HH; discriminate HH | intros g HH; discriminate HH | exact FRM' | split; intros g HH; discriminate HH].
Qed.

(** Case 10 from 0x16d04: gzflush(file, flush), its result dropped. *)
Lemma c10_tail : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre rest : list Z) fl
    (ra t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s4v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  gzflush_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) -> frm0 fc ->
  croom k r -> 0 <= fl < 256 ->
  implM psegs (gbind gops (gzflush gops gfuel r fl) (fun x => match x with (f, _) => gret gops (f, false) end))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest)
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0 (wz fl) a2 a3 a4 a5 a6 a7
             (wz (dp + zlen pre)) (wz dp) s4v (wz 26) s11v (wz (zlen rest)) (wz (Z.of_nat k))
             (wz 79) (wz (bv_unsigned sp0 + -144)) (wz 67464) t3 t4 t5 t6)
        F (wz 0x16dd4) fc None m (seg_rom psegs)).
Proof.
  intros until fc. intros GZFL HW FRM ROOM HFL.
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzflush HW) as (ENV & GZF & STKB & AL).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply igb; [eapply (GZFL r file fl ltac:(unfold in_int; lia) (room_0 _ _ ROOM)
                       (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW));
               [ exact ENV
               | split; [split; [exact GZF | reflexivity] |];
                 split; [rewrite gzw_small by lia; reflexivity | exact (env_wr_okf _ _ _ _ _ _ _ _ ENV)]
               | exact STKB | exact AL | exact FRM ] |].
  intros [r' rr] s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & (RES' & RNG' & STEP' & API')).
  subst ms'. cbn [fst snd] in ENV', RES', STEP'.
  pose proof (gzf_after _ _ _ _ _ _ (r', rr) _ _ GZF RES' STEP') as GZF'. cbn [fst] in GZF'.
  replace (ret_pc (wz 93660)) with (wz 93660) by (apply bv_eq; vm_compute; reflexivity).
  cbv beta iota. rewrite GRET. apply implM_ret.
  step. apply evt_done.
  eapply join_gen; [exact HW | exact FRAME' | exact ENV' | exact GZF'
                   | exact (mode_after _ _ _ _ _ _ _ _ GZF GZF' STEP' (hw_mode _ _ _ _ _ _ _ _ _ _ _ _ _ HW))
                   | exact API' | exact FRM' | exact (hroom_after _ _ _ _ _ _ _ _ _ GZF GZF' STEP'
                                           ltac:(split; [lia | apply Z.pow_nonneg; lia]) ROOM)].
Qed.

(** Case 10, gzflush(file, flush): the flush byte, or 0 with no input left. *)
Lemma case10 :
  gzflush_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 10.
Proof.
  ltac2:(KReplay.run1z (kr_t_HarnessCase ()) [] "#,Z0p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g0000g001IS10p,2Stp,3ptrp,2DSp,2ISp,2Clp,4gopsp,5gfuelg002Vp,8stack_ofp,4addrp,3zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&7dblocksp,7i!s0'3envp,5framep,5wr_okOFg003jS11!t[&2Stg004IS12g004lS13g005JS14Q!s%1g005oS15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g006TS1=Q12Q13Q!sP%>O1S1?O1S1@pB1000S1A!tP$Q1Ag0076S1BQ1<!s%%g007TS1CQ1<O1Q1=g0084!vp3O3O1S1DQ1B!s%'CQ1BO1!sl+!s%Mg009BQ!ut$9nS1E!uk$!uc&FO1S1GQ1<O2!uG'!ug$HO1S1Ig00:SS1JfRg00:mS1Kg00;LS1LO1O2g00;kS1MQ1Bg00<ES1NfEg00<eS1O!t3$E!s+'!t<&PO1S1Q!s2%RO2Q!sM&!tS$SO1S1TO3g00=CS1U!y~@!y_%8GZ_STACK!yju6clientfSfRfQfNfMfKfJfPfOfIfHfGg00>WS1VQ1BfFfEO3S1WOOg00?7f3O1g00@@!u23fVfKO5f2Q!uR~!uRPVfUfTfQfP!uV$SfRfLfKfJQ!uM%IfHO3!uJ$ASS1X!sk%fWfVfUg00AnS1Yg00BNS1Z!u@%Q1BO2O1S1[fQfOfRO7Q1X!tD'!s_$TfUfSfQQ1YQ1Z!{=%!sX%\!sR&!t1&TfSg00BnS1]!vC5!uV5fMO6g00D@S1^Q1;g00DfS1_g00ECS1`Q1;fQO2S1ag00EmS1b!~]1!z7$cO1!s$%S1dO2O2S1e!u:+g00FKS1fQ!#5S;!#5/ifTfSfLfMOB!tD%G[S1g!y]4MO4!sE%HoS1h!sE=JBS1ifSfQfNO3!s9%KVS1jQ10fSfKg00LdS1k!x]&JfIO3S1lO1!sf'N3S1m!#4'&!s7$TS1ng00O0S1of0O2S1pg00ONS1qf0!~''4Q1:!vg%rO1S1s!vl%ti201xpB0120S1uQ1l!tb$!zK,WfTQ1e!te$OjS1v!tD$lO2S1wO5Q1XQ1qQ1ofKO2!s3$nQ1_fKQ1wO2fR!s:&qQ1wg00Q6S1x!t\'!#4#%y!s6$E!s%-5!x_,zO1S1{O2S1|!t+-Q1_fR!}>-!#4]+!s%;r!sy'!s$,S1}O1S1~O2Q1a!t'&M!uQ$NQ1a!sw$8O1S20O2Q1oO3!tI$aQ1xQ!u%3FO1S21O1S22O1S23O1O2S24O2!s$?g00QSS25!#:%%0!},$Dg00RaS26O2S27g00SAS28g00TUS29!sQ$O1!{J6!#=r$4h!#=y,fNg00U_S2:g00V<S2;!#:E&g00WNS2<Q1TfJO2S2=O3O9fUg00XfS2>!#5X~!#5XLYfXfWfV!#84%PfOg00Z;S2?Q1_fLQ!zD&!|-$KfJO3S2@O2S2AO2!sB%g00ZXS2BQ!uo,Q2=O3S2CO2O2Q2COMg00[5S2Dg00\@S2EfIQ1^Q1;!yy$`Q1;fRO2S2FQ!#4#$!tV$HfGfFfR!sO%fMO2fEfDfCfBfAf@f?f>!si+fL!y=$5O1!t?$!sW%LO2f=!sI'!t+$G!s4&!u1%!s?%v!~U$O2S2H!s;'g00]KS2IfYO1!sO,!|H26O1S2JO1S2K!{M&2S2L!uK,2FQ!#6a1!sT%M!{{+2N!t{,!|c1E!s21!s%+9!|i5!tJ,Of<f;f:f9OOf8!u?,kQ1T!sG%Pf7g00_;S2QQ1<O1S2RfTg00_]S2SQ10O1O7O7f0!#9w%!y+$Q1[fSfQfT!#:e0ZfYfWfXfVfTQ!#:U0ZfWfVQ!#:PIPO6!xt3TO2S2T!xt&S2UfRfU!t-$Q!#9p~!#9p&WfVfOfPOB!t?$!#9k4PO4!s@$h!s@<ifVfTfQO3!s4$jQ10fVfNQ!#9W'MfLO3S2V!#9W%Q!#9R%uQ2V!#8Y1ZfWQ2UfN!}6&2VO2S2W!#8T-N!#8T-NQ2WO2fU!#8T'2WQ!#7p3U!#7p1~O2Q2T!#7812TQ!#70/2TQ!#6`B!y2/[fZfX!y6$U!y22[!yh%!y2IQ!y25UO2S2X!y2+YfSfV!y2~!y22XfWfPfQ!y2<Q!y2<!s@'ifWfUfR!y2/WfO!y2,NfMO3S2Z!y25Z!y22[fXQ2YfO!y2'ZO2S2[!y2/O!y2/OQ2[O2fV!y2,[!y25V!y27X!y23X!y22X!y2BQ!#<e,27Q28Q!#<KRRQ2:!#9P/<Q1TfNO2S2\O3O9fYQ!#<7~!#<7N]f\!{e$W!#Js%SQ!#<2$P!#<2/OfNO3O2S2]O!#</%Q!#<&1\O3S2^!v]%^OMQ2DQ2EfM!{v3!~p$_!#;x&UfT!#L$$fV!#;G%QO2!#Nf$fF!#<$&!#;x+P!#;x5PO2fAQ!#;m+]O!#;m0!#:O-2If]O1O2Q!#;;/_Q!#:t%2O!#=9$f=OOf<Q2Pf;Q2RfXQ!#9a1!#3;%]f\fZf[fYfW!#3;1^f[fZ!#3;JT!#3;4XO2S2`!#3;'afVfY!#3;~!#3;0[fZfSfT!#3;;T!#3;;!s@'ifZfXfU!#3;-ZfR!#3;+QfPO3S2b!#3;4b!#3;1^f[Q2afR!z2'bO2S2c!#3;-R!#3;-RQ2cO2fY!#3;+c!#3;4Y!#3;6`!#3;2`!#3;1`!#3;B!xl+_f\f[!xlKU!xl5YO2S2d!xl+efWfZ!xl~!xl2\f[fTfU!xl<U!xl<!s@'i!{z$V!xl/[fS!xl,RfQO3S2f!xl5f!xl2_f\Q2efS!xl'fO2S2g!xl/S!xl/SQ2gO2fZ!xl,g!xl5Z!xl7d!xl3d!xl2d!xl@!#9#dV!#9#7RO2S2hO3O9f]!#9#~!#9#Oaf`f_!#59$!#H>%!#9#$T!#9#/SfR!#9#$iO!#9#9hO3S2j!v]%j!#9#'Q!{t3ZO2S2k!#9#&YfXfPfOfNfZ!#8N%UO2fM!#9;%!#9/%!#9#+T!#9#5TO2fE!#9#,iO!#9#0RO!#9#/a!#9#4k!#9#,!#OB%OOf@Q2Pf?Q2Rf\Q!#Kb6af^f]!~uKW!~u5[O2!u|,\!~o~!~o2_f^fWfX!~o<X!~o<!s@'if^f\fY!~o/^fV!~o,UfTO3S2l!~o5!#\Y2bf_!v53\O2S2m!v8'V!z&'lO2S2n!#31-V!#31-VQ2nO2f]!#31+n!#314]!#316m!#312m!#311m!#31@!w|~!w|/`f_fXfY!w|<Y!w|<!s@'if_f]fZ!w|/_fW!w|,VfUO3S2o!w|5o!w|2cf`!w|3]O2S2p!w|'W!w|'oO2S2q!w|/W!w|/WQ2qO2f^!w|,q!w|5^!w|7p!w|3p!w|2p!w|>!#8,dZ!#8,7VO2S2rO3O9fa!#8,~!#8,Oefdfcfb!~U$]f\f[!#8,%X!#8,/WfV!#8,$sO!#8,9rO3S2t!v]%t!#8,'U!xw3^O2S2u!xw']f\fTfSfRf^!#7T%Y!#_>%OfN!#85&!#8,+X!#8,5XO2fI!#8,,sO!#8,0VO!#8,/e!#8,4u!#8,,!#KO%OOfDQ2PfCQ2Rf`!#8,0!~,~!~,,bfafZf[!~,<\!~,<!s@'ifbf`f]!~,/bfZ!~,,YfXO3S2v!~,5v!~,2ffc!x43`O2S2w!x4'Z!y$'vO2S2x!~,/Z!~,/ZQ2xO2fa!~,,x!~,5a!~,7w!~,3w!~,2w!~,?!va9]!va<!s@'ifcfaf^!va/cf[!va,ZfYO3S2y!va5y!va2gfd!va3aO2S2z!va'[!va'yO2S2{!va/[!va/[Q2{O2fb!va,{!va5b!va7z!va3z!va2z!va<!#5fd^!#5f7ZO2S2|O3O9fe!#5f~!#5fOifhfgfffc!}:$`f_!#5f%\!#5f/[fZ!#5f$}O!#5f9|O3S2~!v]%~!#5f'Y!xu3bO2S30!xu'af`!#oN%b!#55%]!#Y+%!#o^'fN!#5f+\!#5f5\O2fM!#5f,}O!#5f0ZO!#5f/i!#5f330!#5f,!#H6%OOfHQ2PfGQ2Rfd!#5f2!|j5_!|j<`!|j+ffdfa!|j/ff^!|j,]f\O3S31!|j431!|j2jfg!vs3dO2S3!#Gd'^!wg&31O2S33!|j/^!|j/^Q33O2fe!|j+33!|j5e!|j632!|j232!|j132!|j=!vE9a!vE+gfefb!vE/gf_!vE,^f]O3S34!vE54!vE2kfh!vE3eO2S35!vE'_!vE'4O2S36!vE/_!vE/_Q36O2ff!vE,6!vE5f!vE75!vE35!vE25!vE:!#4/db!#4/7^O2S37O3O9fi!#4/~!#4/Omflfkfjfgff!#B{$!#4/%`!#4//_f^O3O2S38O!#4/837O3S39!v]$39!#4/']!xs3fO2S3:!xs'efd!#gF%f!#3V%a!#T4%!#gV'!#{3&!tb&!#4/3`O2fQ!#4/+!to%!#4/,^O!#4//m!#4/4:!#4/,!#D8%OOfLQ2PfKQ2Rfh!#4/2!|N5c!|N+jfhfe!|N/jfb!|N,af`O3S3;!|N5;!|N2nfk!vY3hO2S3<!vY'b!|N';O2S3=!|N/b!|N/bQ3=O2fi!|N,=!|N5i!|N7<!|N3<!|N2<!|N;!v%%kfiff!v%/kfc!v%,bfaO3S3>!v%5>!v%2ofl!v%3iO2S3?!v%'c!v%'>O2S3@!v%/c!v%/cQ3@O2fj!v%,@!v%5j!v%7?!v%3?!v%2?!v%8!#3Odf!#3O7bO2S3AO3O9fm!#3O~!#3OOqfpfofnfkfj!#@d$!#3O%d!#3O/cfb!#3O$BO!#3O9AO3S3!$/L$3C!#3O'a!xq3jO2S3D!xq'ifh!#an%j!~v&e!#OV%!#a~'!#rb&!tb&!#3O3dO2fU!#3O,BO!#3O0bO!#3O/q!#3O4D!#3O,!#Ay%OOfPQ2PfOQ2Rfl!#3O2ifmfkfh!|2/nff!|2,efdO3S3E!|25E!|22rfo!v?3lO2S3!$2['f!|2'EO2S3G!|2/f!|2/fQ3GO2fm!|2,G!|25m!|27F!|23F!|22F!|29!uq+ofg!uq,ffeO3S3H!uq5H!uq2sfp!uq3mO2S3I!uq'g!uq'HO2S3J!uq/g!uq/gQ3JO2fn!uq,J!uq5n!uq7I!uq3I!uq2I!uq6!~{ej!~{8fO2S3K!~{$q!~{~!~{Quftfsfrfofn!#?X$!~{&h!~{0gff!~{%LO!~{:KO3S3M!v]$3M!~{+e!xo3nO2S3N!xo'mfl!#\d%n!~J&i!#Lk%!#\t'!#l^&!tb&!~{4hO2fY!~{-LO!~{1fO!~{0u!~{5N!~{-!#@m%OOfTQ2PfSQ2Rfp!~{3!{z$qfi!{z,hfgO3!{w4!sB%ifhO3S3O!|'2vfs!v:3pO2S3P!v:'j!|''OO2S3Q!|'/j!|'/jQ3QO2fq!|',Q!|'5q!|'7P!|'3P!|'2P!|'7!uX5jfiO3S3R!uX2wft!uX3qO2S3S!uX'k!uX'RO2S3T!uX/k!uX/kQ3TO2fr!uX,T!uX5r!uX7S!uX3S!uX2S!uX4!~[en!~[8jO2S3U!~[$u!~[~!~[Qyfxfwfv!~_$qfpfo!~[&l!~[0kfj!~[%VO!~[:UO3S3W!v]$3W!~[+i!xm3rO2S3!$:r&!t?$!#YY$r!~&&m!#K?%!#Yi'!#g4&!tb&!~[4lO2f]!~[-VO!~[1jO!~[0y!~[5X!~[-!#?y%OOfXQ2PfWQ2Rft!~[3!{a1lfkO3!{^2zfw!uo3tO2S3Y!uo'n!v|0mfl!v|%Z!{g/n!{g/nQ3ZO2fu!{g,Z!{g5u!{g7Y!{g3Y!{g2Y!{g5!uB/{fx!uB3uO2S3[!uB'o!uB0nfm!uB%\!uB/o!uB/oQ3\O2fv!uB,\!uB5v!uB7[!uB3[!uB2[!uB2!~%er!~%8nO2S3]!~%$y!~%~!~%Q}f|f{fz!~,$uftfs!~%&p!wg0ofn!wg%^O!~%:]O3S3_!v]$3_!~%+m!xt3vO2S3!$9`&!t?$!#WS$v!}P&q!#Iq%!#Wc'!#cO&!tb&!~%4pO2fa!~%-^O!~%1nO!~%0}!~%5`!~%-!#?#%OOf\Q2Pf[Q2Rfx!$&|2!vY,z!uU3wO!#al'q!v_0pfoO3O2!{E/r!{E/r!sT0qfp!w5%aO2fy!{Y,a!{Y5y!{Y6!tZ%xO2S3b!{c3b!{c2b!{c3!tn+s!tn/s!tn0rfq!tn%cO2fz!tn,!$;C5z!tn<yO2S3!$5_23!$5_13!$5_0!}Qev!}Q8rO2S3e!}Q$}!}Q~!}QPp+01Bp+01Ap+01@f~!}^$yfxfw!}Z&t!w[0sfr!w[%fO!}Z:eO3S3g!}Z%g!}Z+q!{'3zO2S3h!{-'yfx!#U^%!{T&fu!#HP%!#Un'!#`z&!tb&!}Z4tO2fe!}Z-fO!}Z1r!}Z0!un$!}]5h!}]-!#>%%OOf`Q2Pf_Q2Rf|!#<`2!{'$u!{'/v!vN0uft!vN%iO2f}!{',i!{'5}!{'<|O2S3j!{'3j!{'2j!{'1!t_+w!t_0vfu!t_%kO2f~!t_,k!t_5~!t_<}O2S3l!t_3l!t_2l!t_-!|bez!|b8vO2S3mO3O9!x@$!|e~!|eTFp+01Ep+01Dp+01C!|o'}f|f{!|k&x!wb0wfv!wb%nO!|k:mO3S3o!|k%o!|k+u!|k3~O2S3!$47'}f|!#SN%~!|:&y!#F`%!#S^'!#^>&!tb&!|k4xO2fi!|k-nO!|k1v!|k4F!|k5p!|k-!#<k%OOfdQ2PfcQ2Rp+01A!|n3!{$$y!vD0xfwO3O2O2!sW$!{$+!sI/yfxO3O2!{94!#5D$!{<:!su&S3q!{?3q!{?2q!{?/!tL5zfy!tL<C!tL?BO2S3r!tL3r!tL2r!tL+!|ce~!|c8zO2S3s!|c'F!|c~!|cTJp+01!yw$Hp+01G!|m1!#:h,!|o&|!w`0{fz!|o%tO!|o:sO3S3u!|o%u!|o+y!|o2!t?$O2S3v!|r&!tK,!#Qk$!sG$!|J&}!#EZ%!#Q~'!#\>&!tn&!|{4|O2fm!|{-tO!|{1z!|{4J!|{5v!|{-!#<4%OOfhQ2Pfg!|{&E!#:k5!vK-|f{!{,<F!{,?EO2S3!$4{23!$4{13!$4{+g00a2!{/a!wF$!{28}O2S3xO3O9S3yp+01I!{5~!{5TMp+01Lp+01Kp!{D'!{:$!#932!{5%p!{@$!wk/~f}!{8%z!{8;xO3S3{!{8%{OMS3|!#3=1!v5'3|O6!{V&|!{V6FO2S3}!{V-!tl%!#D^$!sG$!s[%p!#6E$!#Z[%!{_+!sx+!u:&!{\3!s=$O2fp!{_-z!{_2}!{_4M!{_5}!{_-!#:~%OO!#{]+O!$x%0E!$x594Q21O1S3~!$xq%40!s/'!s,&2!$xB+S43O2S44fj!|g&H!|g,!wN%!%5y~!%5yNp!z15!#6E+!z+,!#6c+!#6T,!z/%!wm$f0O3OO!#h:$!sV+B!#h@'!sU$f1!#hC&!#]'/!sP$f2!#]-$n!x}&D!{9/!tE$f3!#=y+KO2!#4I1!sZ$f4!#4L'g00bDS45!{7$5!#3PdH!#3P75O2S46!#;\&O!#3M~!#3MRSp+01!z9$Qp+01Pp!#3a9I!#3M+F!vo3Ef5O!{-$7!#3P946O3S48!|j$48OM!#34&p!#;2+!#37/LO2S49!#37%S4:!tY1!#=A,!sS$!~d,GO2S4;!#GO&!#QD'!#3F-F!#3F-S4<!sc,FO2S4=fv!#3L+!uF%!#3L,5!#3L3SO1O2S4>!#3O/49!#3O%S4?Q2O!#4x&OOfqQ44fp!~J&N!#<3,3i214DLENpB1121i223DLO!s3$2i234DRNG!s4$3i244DATA!s4$4i252HW!s2$5f}!#33~!#33R!#:9;!#BR+!#Bk+!#B\-!#:<%Q1Y!yS$!#360!sY$A!#36/@!sP-!#3<8A!sH-!#3B,C!{-3B!sN-!#3H%J!#3H7C!sO/!#3N&cNS4@!#3N3g00ddS4A!#3SC!%:/$Q1BO2S4B!s`%f0S4C!#45E!#4-+GQ1oO8Q4B!su+!se'Q27O2f0g00g@!t[E!tM$hKS4DQ1DQ26f1g00hkS4EO4O7i262x0i271fi281zn2001126000120127128!%@o%4F!#5K$N!#5K~!#5KR!#5F1Op!#5F5p!#7t$!#5K&E!#9<3!xr/S4GO2S4H!sK'!s@&2S4IO2!s5+MO6!#5K%B!#5K5KO2S4J!#5K'!tY2!#_K&!sP$Q4=!#590!#hn&!t{,!#5;-!#5x,EO2S4Mfu!#5;,!u0$!$MK&4IO2S4O!#5:/R!u@%P!#5:0J!#5:'QQ2O!#C2&OOS4RfpQ44fo!#5=%M!#5=&g00iKS4SQ1H!tn$E!#At8!%;7/4!s87!s>/4Q3~O1S4T!#B/&U!#B<-VO1!s$AS4Wg00inS4XQ1HQ4WO2O3S4Yg00jag00kMQ4SQ1GQ1OQ22O1S4ZQ4X!s7&!t,$2O3!sI'o!sA-U!sA-3Q1QO1S4[!#Dr/23!tS,\Q4XQ4[Q4\!tN%]O4S4^!sU$6O1S4_Q2Dg00l?S4`Q1<Q!s+@g00ll!%=t$4ag00mYS4bQ1<fqO2Q4aO4Q!s5%xO2S4c!s8/~O2S4d!sr'a!s<%Q4O!s^&S4e!sQ'!z[$O2S4f!tN1!sZ+M!t:1|O2S4g!sL32!t$,hO4!t&/BO2S4i!uX7!sb&fv!sa+j!tB'=O2S4k!t34L!sP+l!t1/AO2S4m!u592G!sZ+n!t>&zO2S4o!tT3s!sN+pO4!u9$2R!wd=!s\'w!s\+q!t^,!~^$r!vg4P!sR&!u1/!}[$s!t&9u!t&+t!s8&{O2S4u!sN3t!sN+v!t',Q4KO2!u0>Q4L!xF1}O2S4w!sL4Q!u'6@O2S4x!s}:N!s}1yO2S4y!u%3r!u%+z!w3%O4fpQ26!{Z%n;S4{Q1;Q!#4m'1oO2S4|O3S4}!s9'!%Qn1E!#3c/!#Ni&!}M'~!s1+50O2S51!sl7EQ42O1S5!#O='S53O2S54n010!s#$20000S55!#5i4O7g00nhS56Q1=Q1IO1S57!ud$IQ4YO2S58O2Q1MQ57g00oBS59Q10Q44O2Q58O3dS5:Q56Q26Q4EO2S5;Q1MQ26g010DS5<Q4YO1Q4E!sP$=Q!t5&Zg011DS5>!#?T$5?O1S5@Q4bQ5?Q4DQ!s?$Q4^Q4_O4O2S5A!tS&@g0120S5B!s~%5A!s~$Cg012aS5D!wN$144S5Eg015<S5FQ2D!{u=!s+%zQ4y!xj&xQ!#3h$r!y<4k!sH&wQ!#302CO2S5G!sW1!|d&Q4;O2Q!~T%!#3R'nQ4uQ!{Z%!}dE!#5t$S5H!t>,LO2S5I!{#4>!{X-!#5j'jQ4gQ4t!|n/:!|nB<!{o+!#7-4?!t2-!#4g9!#Kt,!#N^,!#FV0!t0+oQ!#4d&O4fqf0!#K`72i291ypB0129!|z%Q!|u'g016CS5JO3g016hS5K!s>$4g017MS5LQ4[!s7$]O3O3S5MQ!sG'!#?S&_O2S5NO3S5O!|;-101Q55g0188S5PQ4}Q43Q50Q53Q4_Q4[Q4]!{0$BQ!}L%Q!s4'!},$RO9O4Q4}Q26!|$%f!sK$S!|#%Q4}f0O3S5T!sF$TQ!#UQ6!#H|F4B!sP$!#HlPK!#Hl%!#G:%R!#G:~!#G:RVp+01Up+01Tp!#Un&!#GD+Np!#Un'!#G:+I!z#3H!z#,S5UO2S5VO2S5W!#E,$5X!#G0-S5Y!~{Ft!|P$aO4Q5G!~{$S5Z!}B,NO2S5[!{p>p!#;s%5\O2S5]!~+&^!|M$!#3N1FO2S5_!}R:o!s`&`!t'3JO2S5aO2S5bQ!#?E0EO2S5c!sj'n!~-$qO4O4S5d!#4#Du!t?&e!sw,OO2S5f!~O9!#Hw$VO1O2S5g!#<k5MO2S5h!t54!#6w$S5iQ4xQ5H!#4W,!#Kf4!tN$j!#Kf&5k!#4w@!#KU-I!#KU+S5lO2S5m!#42'i!s_;Q5j!#K$&5n!uH6DO2S5o!tK?5V!#5B,wQ4j!#5@$S5pO4S5qft!#4}$f1Q51Q!#=E4rfs!#5e%Q!#ZG0:1KpB112:f1!#3['g019OS5sO3g019oS5t!#;S$:MS5uQ5Jg01;aS5vQ13Q14Q1PO1S5wO1S5xQ4SQ5x!#J\%!s/$O2O3S5yO2S5zO2!uG$MQ1<f0Q4|O3i2;1bpB012;S5{Q!t8$!wu-oQ5!#rD$5{Q5!#7U$|!#]]+!x>&!s:$S5|!sR&g01<IS5}!sd+6g01=dS5~g01>LS60Q5JQ5L!tm$;Q5yO3O3S61g01?8S62!sD$x!s>%6!t{%Q61Q4|Q1<eO3Q!#Xf$5YQ!w<$51!vx5Q!#O}8EQ!#O?&!#B9%63Q!#Nh$63!vD$64g01@NS65Q60!#Ni,!sR$6!#NN%66!#Nd7!w-$Q5yO4S67Q4_!#4=85ZQ!#3i'5^!#<y&|O2S68!#3K&5_Q!~3'5pO4!$OG+!#OU,!#D{,69O2S6:!yv7S6;Q56Q!#D3'64O2S6<!#D3&Q!#D-$51O2Q6<O3dQ!#Cx&Q5<Q64!#Cs&!sj$!#CX3!u\$O!sx$=!#CX&Q5B!s^%6=O3dg01A:S6>!yi$<Q5EQ!#CIGj!|n$aO4Q5o!#CI$5!#O~35b!}@&b!{1$O2S6?!#7'3GO2S6@!wF1e!#6r2K!~s$6A!#6o$!#7Z+n!#4s+!#6_D!#9L$S6B!tK,PO2S6C!sJ-!#6_3W!#s}%!#4:%!y-,`Q4mQ5i!#6>?!t,$!$f~&!#6;LJ!#6;,6E!#5$+!#Fr+!#6836!$fV&!ty-c!t8@!#=]0I!#=],6FO2S6!w^$H!#Eq-qO!#Dg&uQ6:ft!{1&R!#Dh0<1tpB012!~m&f0O5g01BMS6I!~p&6;g01C\S6J!#~/&!#9%%2IQ1KQ1L!|@%KO2S6LQ2?Q6L!sA$L!v/%MO3!s^&5lQ2?Q5l!#O\$6NO3g01DGS6O!s|$B!sM%O1Q1Bf0!#b{$!s9-Q1Bg01Dl!s9%f1f0O3S6PO1!#Fw$!#cS%6QQ6LQ5lg01EJS6R!t$'!s%/_!t/0!s19_!sS&56!tF%F0S6S!tT+FSS6TQ1_!tT$2O4O2i2=1m!sc$=i2>1n!s1$>S6Up!#aU&I!sr%!s1$O2Q6K!yL'g01G7S6VQ11!ts,2!v}%!tk91!#Gu%2If0O1O2!ur'W!wV'!t%'!sN&!z]-XO<OBS6YQ6MQ6NQ!v?82?!v?E!sJ$!v?+Q!v:'Q6TQ2?!v5,!v0%!v'%!w_%Q6Y!y4'Q1oQ!umN6WQ1LQ1o!uK'!y[$ZO<OBO<g01G\S6[Q!#ef$V!zW+2Q1n!#BZ+!v$/\Q6O!tJ'J!tD$ng01HCS6]!si%!s\,!w4'!s6&O2!w-46XO<frO4Q6\g01HeS6^!#4<%Q1nQ1o!#4L-g01IJS6!#3A&R!tr%1op!#o3&!sW$1RO2S6`!s4'Np!#vF$RO2O2!&<d$!s+%g01J;Q1yQ1{O2S6a!$EL$Q1yO2S6b!se'{!#p3%oQ1|!sf'S6c!s/'d!sN'!s\$eg01JcS6fg01K?!t&%f1O3pB0000i2?2Ha!wZ$?S6gQ6eQ6f!sf'|!tk-!sF$hf1Q56g01Kcg01LI!t4'O2Q6beS6iO1S6jQ6c!wN$Yg01LjS6kO1Q1CQ6k!|+$MVS6l!~R$O2S6mg01N4S6n!~w$g01NRS6og01O6S6p!s;'OaS6qg01P@S6rQ6rg01P`S6sg01Q@S6t!}~%QkS6u!s1%RNS6!#6b$5O2S6wg01S1S6xQ!|N1yO3S6zg01STS6{g01T;S6|!{`$zQ!sT&!zW$}O3O4g01T^S6~O7g01U>Q!tn&Q6sO2S70g01U`f0f2!#[g%5s!#>2$26g01VRf0f2O2Q5s!#>5$W>!t+%f1O3O4S71i2@4__ffpB212@i2A8__varmap!s8$Ai2B5__wit!s5$Bi2C4__x!#6-$!$-7$!#7u%!&4~%!uY%72Q2?Q72!#B\%!x7$Cf0p+01PO1i2D7__arith!s|$Di2E6__sat9!s6$Ei2F!s6%8!s6$F!s<'G7!s<$10!s7$Gi2H4cstr!s4$Hi2I3HK!sA%IO4!#9^3g01W]S73Q1BQ5UO2!tw%4!tw$4Q2IQ!sA%!#r3'!#lH$e!#9n&WQ5XO3S75eQ75g01X=S76!t0,JQ6GO2S77!~D$!#Vf~!#Vf+M!#Vf0T!#Vf~!#VfRXp+01Wp!#Vp/!#w66Nf0!#V,+!#EZEqQ4d!#AP%c!#EZ$!#CR+!#A&&6A!sH%!#I0+!#D''HO2S78!sW0!#DJ&!#EP+L!#B1$lO4Q!#E|+n!#D&+!#EMD!#GM$S79!tH,QO2S7:!#Bw8!#8#$X!#EM1!#H&&5eQ4iQ5`!#EM?!t,$;!#EMS!#?#'!#Dv,Q5o!sY;Q7;!#EJ4_!t5@!#EJ0J!#c&9!#IH+O4fvQ6:fu!#EA%S!$Dr-pB0128g01XYS7<!yy6!#]k+!z'8p!$4e5Q6F!tc'!#</%!$AV7p!$]Y-!#}+%Q6H!$sK'uf!{^%f9fpfoQ!#?,'W!#?,6W!#?,/7=!#?,4Q!#?$$W!sW-!#?$-W!#?$<sO4S7>Q7=Q!#>~$X!#>~1!y}$S7?Q6!xp'RO2S7@!#?#+KO2Q!#>t1M!#>t5S7AQ6aQ6dQ6gQ6hQ!#<q%YQ!#<i1Z4S7B!#:R%!#<_'ZRS7C!#:j+qQ6r!s%$sQ6o!s=9tQ1BQ6}g01[6S7DQ6}O4Q6~O7!sXG]S7E!#<I&sO2S7F!sc&O7Q70Q71!#;F$!#;:$!#;1$!$KX&oQ1o!#A0+sO2O2f!#9\$D!#:6$!#:B-!#:7$!#:/$!#:$%YQ2?Q77Q4IO2f0O6i2J1!sB%JO4OBi2K3sf!s_%K!{F$:!#\]'Q4EO3g01\DS7G!#i:~!#i:4J!#9R0Q!#9R~!#9RR!~H7!~>8!#i:+H!#472G!$1N/7HO2Q!$1;4!#:+Cv!#fA&Q4i!#X`%h!#5d=!tX$!#5L/!#\H&!#Tf05iQ5]!#XF%!#72'n!#cd-!#9w85`!#WS+!#9Y7U!#9Y1!#u7&5H!#UD+!#9Y;NO2S7I!#9YSH!#9Y6!#u/+!#9Y4I!#9Y4G!t5?7!vq/!#w/&O4O4fsQ54fr!#9?%P!#f]-Q7!#GS%Q26Q26p-0f0Q6fg01\cS7Jn0112;!#gK&i2L1e!}Q$Lg01]@Q4Ef0O6Q7JQ7GQ7Jf0O2!~/&!#Qc$:!sf&1!#u=$f0O!#3f$:i2M2b!#3C$MOBQ!$JolG!$Jo6!$9W,7K!$Ju&!$<P~!$<P~?Q!$;~'!$JT07KO3S7!#C:$7L!}o+!$9U:O7O3!x;%!#L3$!wx%3!s+$4!s+$5Q1!&gc,!$GQ~!$GQP!#@V1!vA,!$Sh+!#5R+!#@M,!$Eg/V!#^6'!$GX0!s`$E!$GX/!s_&f2f1!sT$!$G\8E!sL&3!$Sz$!$G`-G!#6s2F!sR&4f!sP$O!$Gd%NO!$Gd6G!sS&5f4!sS%!$Gh%1]\!tR%f6f5g01^;!s5%!v$$!sZ&6f5O3S7Mf2O5O5!sR$O1g01^_!ue&!y&$J!ue0I!sb&7f6!ue%S7N!#B8'1^Q1>f7O2S7Og01_nQ6EO1S7Pf4Q56Q1@g01a6Q1?Q7Ng01a!&/h+!$Is$!#Bo27?Q7@Q!#AwFQ!#Ar1!#@|BQ7DQ6y!#AQ&!#@j;!#@g$!#7?&!#@_N!#su%7PO2O;Q1MQ1=!|<$?O1S7QO1S7Rg01b4S7S!w3'Q7P!#G+'4Q4bQ7Q!w3$?Q7OQ1Y!sb&T!y$$3Q!#gJ'!#gB%K!#TH$!wD%UO1S7VO1S7WO1S7XQ1_Q2IQ!s>%Y!#\k$7Z!#gU'1_Q1_Q7Y!#H<-[!s3/\Q!sT$!#geF6QQ7XQ7\!#bNQ7W!sZ-!s]+K!s]+Q7!#eR&7]g01c9S7^Q7VQ7[!s[<7]Q7^Q7UQ7Y!#J4%7YO2O<O<O<Q7ZQ7Z!s='ZO2O<!#KS+X!#KS6X!#KS0_!#KS;X!sW-!#KS-X!#KS<tO4Q7_!{_&Y!#KP1!&^r$6^!xN&9O2S7`!sJ-Q7`!sH%_p!#KI'!#Kl+M!#Kl4O!#Kl5!|p7B!|s46m!|nJuQ!#`5%yO3Q6{!s7'w!#J{&!z>$aO3S7b!}:B!#_%4Q72!wO,!#_9%!sv$c!#_%+!#]?'f?O2O1!#??%!}o<i2N5cstr!~>%N!}~/!#^a'!#^9+!#TT,VQ1Bf8f7O3O3S7dO2O1!|8$!#^N&!#7S$7d!tw$!$^6%7O2!#en$3S7eeQ7e!z7,Y!z77Y!z71f!z7<Y!sW-!z7/Y!z7=uO4Q7f!z7&Z!z72Z!z71:O2S7g!z70g!z7-N!z72N!z75P!z7fg01c]S7h!#RsVQ7DQ6w!z/&S7iQ2QQ6rO1Q7iO8!z?Fp!uD%f!wN$j!#kD,!z00@O2O1f5!#Fk%!#8{@!z%0!vJ'!y<$8O2O2S7keQ7kQ!$^I5!#R2|Of:!#R1,V!#G/~!#G/RZ!{5$p!#dg/!#]b7!#R1+M!#Ag2L!}l&:f9O3S7!%M-$7mO!$k3%f9O2O2f9!$\N,J!#OL5SO2S7n!$7f&7o!tN1!#H\$p!#EF&S!#R6+NO2S7pp!#^x9!to$!#^}&!#P,/M!#P,-S7q!sx,MO2S7rf}!$\s+7mO2S7s!#b9/7l!s_%t!#RG/!~@$S7u!$\{/7n!$8y&7vQ2O!$^X&OOfxQ44fw!#JI%U!$3t+Y!$LM$!#U`D5iQ4m!#hD%@!#Q]27tO!$:74RO2S7w!#R687!$Qy&Q5c!#i9'f!#Sw9!#j,$S7x!sc'pO2S7y!$?N%!$UU'nQ5GQ5eO!#i6Gx!sz&z!t~,!y-${!tx4u!uQ,!#iT'79Q5oQ6B!#VL,7o!#V/@7!$\c'!#gu+!sB+v!t2-8!sf:!$YX&!#jI+O4O4fx!$KR/7tQ4|O3S7|!$=b77}!xr5O7Q5:Q5=Q5CQ5DQ!$5DL5`Q4i!ta%!u',!#j:;f;f:O3S7~!z]$80!uh-{!uh37y!vH,!y2&!$Rh0!w}'!|Y,OO!#o8'!y^,n!wl,!y$E!{C%S81!y$,TO2S82!uQ9!}<%[O!#\]/!{U+7xQ5cQ79O!#\]>!t,$3!#\]SN!#\]6!}J5!t>+83!#\]3!$^r9!w|5!#4n$7~!#o30!|v-O4fyf0fx!yl&V!$5M-pB!$S237tQ5JO3Q5MQ!$RI37}Q5PQ7|!$RD6QQ!$R-%7|Q26Q!$Q|+!s|$8!$D?$f0O3!t<$!sA-!zF5=f<!uD%!sZ,!#hF~!#hF3Sf>!#=:,Z!#=:~!#=:R^p+01]p+01\!{C$p!#{,9T!#=:+Q!yD3P!w,&>f=O3S84O3O2S85!#=:'=O2O2f=!#hMH79Q5!$k_&r!zk?84!#3]$6!#9~5VO2S87!{W>!u>$!{D,4s!#i''[!}J95G!#32%8!sm3R!#45+!#jF+nQ6@Q7z!#45G5!$Sh%8!#|G,WO!#42?^!#420!s]+UO2S8:!un4!#7Y$S8;Q78Q81!#4P?WO2S8<!#4PSQ!#j/7!$Ta91_Q8<!#j/4I!t5?85!#4;,_Q7x!#4;'|Q5rf{!#4<%Y!#dA-!$Qa2!~}:<f;!~}-S8=Q5sO3Q6Z!#O}&oQ5!s?$>dS8?Q8>Q5tQ1BQ5|!sD$!$3]%dAS8@!$Pq%!t25?f>!{}%A!zt%Bf0O2S8C!t9$!#~@$f1Q1of0O!#4|&!st+!{I$1oO2S8D!ti%!$0s$8!#Z{&!sS$f0!sJ&E!sz/0Q1NQ8A!'>J,:!#El%8Fg01d^Q8AO1S8G!tE/8F!sq&H!t=%1!t7%X!t:,1!u5%I!sF&MQ!#e%&S8J!#|7%8KQ6P!sX,2f1O2S8L!sX$S8M!#P^%8M!sd&3f2O3S8N!$<k'f8!t4%f1n20!#9,&12!s-%!#\y$!$A6&!tn%8!$WA$=!s+$>!up%!wI/Af@!#eH$!'B^@!s%~!s%:}!$U=-!s$wS8OO2S8P!$;&%S8Q!{@&!s9$O3S8RQ!#|z~!#|z6WfB!#;Z,^!#;Z~!#;ZRbp+01ap+01`p+0!#56$!#;d+!#R4,!#;Z+U!#;Z2T!z3&BfAO3S8S!~[%T!#;Z'AO2S8UO2fA!#;]H8;Q4s!#5T%!#6T:!#;]$SO2S8V!#8m7ZO2S8W!#6d=p!#9:&X!#6i'h!#;`&!#O>2!se'6@!#9T%Y!sp3VO2S8!tB$[!#;f$!$89+nQ4rQ89!#;fG78!t/&\!u@,[O2S8]!u~9!#;i$b!#;i9Y!#:r2aQ5_!t/&^!#9z,a!#?m&S8_!#;w?!tY$`!#;wSU!#Uy/8a!w7+!$$z91_Q8`!#;z3!$=~4!#;z/T!#<z/88!#;z&p+01AQ51p!%ZR$Rp+01]!$#121BQ8V!#9X%1BQ1Nf0Q8O!#:%$!#9U,_Q8!uB-S8bg01fX!{b+!$dC%BQ1NQ8b!sg,!t0&1N!#eA+BO2S8c!sr/d!sV&!tR&!#;%$!tJ,8dg01goQ!sN$!#en+c!#en6c!#en/8e!#en;c!sW-!#en-c!#en;!vd$O4S8fQ8e!#et%d!#et1d!tE%g!#eU%W!$9W$8h!#eX+W!#eX4Y!$9W68i!#e[0_!v_,GO!#k2,S8j!v\&!sx$8j!s1,!s<,!wE/IO2S8k!#ks,8O!tK3f2Q6iO1!#fu&BQ1VQ6kg01hRS8lg01i>S8m!$O^$igS8n!s1%jP!sR$b!th+og01k1S8p!s>$K!wv+1S8qO2O3Q!sk$Q!sF,!$^1$8r!s9'LO2S8sO3O3g01kZS8tO2!#hU&O3!$<V,lFS8u!sr$!#o:$lQ1Bf!}$$vf2!#y}&O4f!#z1'O4!#pC'!#i,9!#hX-!#iOV!#8w$6O2S8wQ6{Q!#pc+!s}_8wQ7Eg01ldQ1BQ7aQ13Q1zO1O3!t+4C!#kT[z!$?DHzQ!$??'!yZ$!$?<&O8O8!#l%Bi2O4__x!#VH$!#z_'p!#E:&Q1_f1!#sH$8xO3Q1qf!&dx0oQ1_f3!{m/yO2Q1qQ8y!{76!#m+-!s+$Of0!#=a2]Q2!#Dg$2HfAfBfEO5!#mB,G!#mB4i2P!$TB%!u\%P!#mM-!#5h,8d!#5`$!#4g'd!#4g6d!#4g0z!#4g;d!sW-!#4g-d!#4g?AO4S8{Q8z!#4g%e!#4g1e!tE%|!#4g%X!#s>1X!#4d4Z!#s>Gp-0!u:$!#sA1!}c/!}H&f1Q6m!}YQ!#{5F!xS%PO2S8}!#{@+}!}Bg!|<%8!sr3g01mG!s]7f3O6!|$GQ4__p!$7H$Q!v^'!y`$7!#<B&jf3!{?:Qf0Q7JQ2Hf7fAO4!{$-!$/AA!s+$:!s+%!#u|%!s4%J!s@/!s8'!$Hy,8=Q4EO3Q!#S99Q8C!sF$!#R[9D!sc%!#RH5E!s]/0Q8FQ!#Qt-H!s^%1!#Qi1I!$JU&mkS8~Q8JO1!#<>%90Q8~Q6PO!#U}&8L!sR$S9!sH&Q91Q8~Q8N!sY'g01nD!#QSC!$pG%!tX&9!wR%9!s+$0Q8Q!sy$RO1!%$S%5uQ8XQ5vQ!%%K+!}_&!%%P%!#D['3S92O2S93O!%%U'=!%Kx$94Q1=Q7QQ94Q!$3n'^f0!$3m01<g01neS95Q1>Q1;g01oPS96!s1$209S97Q1>g020WS98f0O1O4O3S99O2S9:Q2Ri2R2bsn101!ug%21112R00!t''21WS9!#XR$>fCO2O1S9<O2S9=!w|&;S9>!%'B1p+01UQ9!#Y|$!sD%7RQ!$5k-!su%BO2S9?Q7TO3S9@O2Q7RQ1MQ!up-f0Q!tt$!tn69=O3i2S1o!tT$S!tQ&9;Q9?O1S9A!vm&94Q6?Q!t|,Q56Q9!#Iv&9AO2S9BO2Q!v^'Q!vY$Q!vT$Q98Q9@!vP%g022`!t%$O6!wU,]Q8a!wV,f:!'B:3Q8XO2!v$'5}!v7-6!%>B%8X!%,e+9!x~$CO3S9Dg0247!sD$x!s>$!{z%94g025N!tM+9D!#8Y'7QQ9!zd%RS9EO5S9FQ9B!$/5%94Q!s5$Q94!%-E+!#Ur~!#Ur,XfC!#Ur,_!#Ur~!#UrRcp!#Uw4!#j]1!#Uw$!#Ur+V!#?72U!#Ur%CfBO3S9GO3O2S9HO2Q8cO2fBOMO6S9I!#Rr<!s+$88Q4f!#QX$9JQ!%'C:!tI%9G!#PE/S9KQ!#SD+!s]'8[!st&LQ5[!#UL'!#wP0!#T2&!#U;+WO2O2S9M!#U8%!#U{'nQ5IQ!#SA$S9N!#w2D!#X'$S9O!#TY+\O2S9P!uN9!#NR,!#Rl+!#X&'8YQ5hQ8^!tL%Q!#Tj;!t0$R!#Tj'S9S!tl:!#Tm3V!#if6!#Z8;_Q9R!#Tj0S9T!#X_/!s]79HO2S9U!#Tp'!#Y$$S9V!uM%W!#Tv$BQ5!#T~%!#Tv$^!%8fA!s%+!%aJ7!%T}&5wO1O1S9X!#b&39Y!s95!%`g$HQ9Z!#:?$[g026eg027QQ4E!%94%!%9J'1OQ!sk$!sQ$\!%9p,KO1S9]!sL-!$ll$3Q92O5S9!$-4<!{6/9LQ9=!z}$S9_!{$%!z>'9WO4S9!}j$!%gl'!%9],!%W,+O2S9a!vs8O7S9bQ!%9]-9[O2S9cO!%9]14O2Q9c!%9]29[!%9]@9!%V7'9dO!%9],!s^$9dO3dg028=Q10!t_'!tl%!#8h%ZQ9CO3!#8/'9EQ9!%:'&1Zg029WS9eQ1AO2Q4DQ!s1$g02:@g02:i!w;$<Q9\f0!}`=!|m%9Q4r!{,&fQ!$qw:!#kB-DfCO3S9g!#45/Q!~;,!sf'9M!s}&h!|[$!#42$8!#_;0!#3%&!#42+X!}s%i!#42%!#4a'n!~d/j!#42D!#6M&k!#42+]O2S9l!uW9!#Mu,!#42,!zF'8\Q5[Q8Y!tL%m!#42;!t0$n!#42,o!tl:!#423W!#426!#8W;_Q9n!#422p!#fV5!x3<!#5M$9g!#:M$q!#5M,!#87$S9r!ub%sO4O5p+01C!zV&54Q5NO3!}-%2R!sC%_!%45'0!$3E%9bO2S9tf0g02;YQ9tO1O;!#?`%9IQ!}o'!}P:!%G,;!#501!#5H2!#5`4E!s%4z!#5G2u!s3/v!sD1O1S9w!s95x!#5z&x!#5O$yQ!%HG-!%p&-!sd$!%HD,OQ3~!#J#$!sF&v!sF,!#J9$9uO1S9z!#JJ%9z!t0%{O4S9|!$=AA!#>z>_Q9H!+0T&5!u<%}O2S9~O2S:0!{Z0!#6i-S:1!#6l':2!#6l8!wB-4!vA':!%r4'O2S:!#:s8O7!#6{0yO2S:5!#6{19aO2Q:5!#6{3y!#6{A|!#6{&:6!#6{/yO1Q:6O3dQ!%IUL!#5o16?!}%%:7!#5N-9h!w7&!#MF'D!%02$!#:^$:8!#5T$!#4j&9s!#>1$CQ!v<%B!v<&_!$6A3<Q5~Q60Q9U!#JJ,{O3O3S:9Q:0g02<kS::Q1<Q:9!#4D1Q9UO2Q9!&=N$:0Q62!sn$x!sh$Q5}Q9H!sD%6O5!}U,!xX':4!}UX4!s;=EQ!+G?$S:;!|e4:<!s95=!|x&:=!{n$:>Q!%RA2M!|]/!si$!|},!#?g-!t?$!|x-y!#T<&!$U#$:?O4S:@!|p0!{b%!xM&QQ!#E$OyO2O2S:A!#D~,!#DU&!#C{$O4S:B!|_9EQ!|M,S:CO2S:D!|PG:>O2S:E!|P2:4O2Q:E!|P3:>!|PA!v&$!|P%F!|P/!s^$:F!|P`!#4H2q!zB$S:G!#<l,S:HQ9PQ!|F/S:I!wW-mQ!#<M1:7Q6CQ!#;O&!#:`$!|s+D!|sI8Z!|s,:?!|s%JQ:AQ!|n&!$P`2Q8ZO!$[[%2Q:AQ62!si$x!sc$!#UJ%!x|&!|p1!xi&!xG:!|p4!#:u-!#Iu4!s%F2!%w>+:K!|v3!s$,S:L!s95M!};'M!|9%Ng02=I!%\73OQ!sc$!&'u,EQ1S!si%O!sE$KO1S:PQ4XQ:OQ:P!st%QO2S:R!}/&!v6'6:!{W:S:S!{Z1NO2S:T!{Z3DO2Q:T!{Z4N!{ZBR!{Z+U!{Z0NO1Q:U!s^$!$M:6!zVA!#3/=W!#oe$:V!#C{/!{%1S:!#P+%!%DO%!{'=9!#C&%:DQ5LQ:O!s2$QO3O3Q6:g02>5Q:CQ69!wD$!%s5&69O2O5O4Q!%W2$9IQ:S!#``-fC!#b{$!#[v~!#[v,YfD!#[v,`!#[v~!#[vRdp!#[{4!$GZ6Z!#[v+WQ9qO!$2F&CO2S:XO2S:YfC!%CS:!#5L$!ya&hQ!%aS+!#>z,!y#+!|5&!y$7!%>I$;Q!$$W28gQ8hQ!$#_2j!#~E1Q8l!#}N&n!s+$oQ8rO3Q8sO3Q!#}78!#rM&v!#r;-S:Z!#r>`!#Ky$!#F2%2S:[!#|T8!skAw!$o/+:[!#zk%9}O2!#|>'!#qeB!s+$!$v@/f1Q7c!$@}'1Q1_f!#BE%3!#y~F\Q1lO3O2Q8kfAO3!t:$!$z;H!#ye%cQ9~!#pa':XQ!%Mk~!%Mk0ZfE!}W-a!}W~!}WTep!}\5!}=$!}\3!}W,X!w`3W!#X4%EfD!%&t$S:\!}x+DO2S:]O2S:^fD!%NMF8_Q5I!#7~$7w!#8W7f0!#Y</l!#9&29!$_J%!sY/!%iu%!~v&!#bV0!#X?&!sQ%p!$;+$O2S:_!#YH$!#Yw+n!#Wz+!#YED!#[i%:!%~8%!vs$O2S:a!uK8!$#V-!#[i59OQ5fQ8\O!$<:>!t,$b!$<:SX!#Bk%!#<=&!#EM=:b!$<23!$bk4!sZ/:\O2S:c!#II'!#]#&!#E=&D!#76%C!#76%`!#7638!#|&%1_!}k$yO2S:d!#3['!zRD!%Br,3S:e!xG%f!{4-f0O2Q:]!#45$!t>$!%mg1WQ2IQ8qO1S:gO2S:h!#:J-!%,A%3!#:K%O1S:i!#FZ'iO2S:j!%,O':VQ!s4$!%,/I:hQ:VQ!%mA^!%lT$W!tx%!%lT'WO2Q:gQ1y!%-3Q8qQ1y!#A8%!uX$<OBQ:jQ:j!s;&:jO2O<Q!$/u28|!$|E+EO2S:k!$|E-:kO!$|E+Y!$0,1Y!$0,4[!$|EL!$0,4!#<I,!#;E?7bQ6{Q!%dn%!%'T'!#;T&7aO3O3Q:[!$8k+!#;QQQ7!'mQ&0Q8xO2f1O!%cY'!#;F'!yn+KO2!#i_$_!$|UT!%c;1W!%'`5V!#hs&!|91l!#Z%%:j!%'h,!{\'!|{$!sI$2S:m!{w/:dO2Q:XO2O3eQ9qf;!$7V':mQ:Y!#<o+fQ!#<o~!#<o0[fF!#<o,b!#<o~!#<oRfp!#<t4!$S>+!#<t,f0fE!#<-G^Q5h!#7o%{!#7o9v!}B&!#7n-!#:6+!sY':_!#<64F!#<6/!$gJ0:!&:B3!+$`$!#<3$!$Qs,!#:h'!$f[DI!tQ-!v4$O!$fX?f!#<,1!#>Z&9kQ6CQ9O!#<,?_O2S:n!#<,SY!#<,2w!sT;Q:n!#<,382!t0@!#:t0XQ1W!$s_1!#?v+!#<?$E!#<?%D!#<?%a!#<?5!%cm$!#D%6!$ZU1!#Ni7p!$Z_+:efDfEp!%dX>!%dS<p+01IQ:!tK$!%+m+!%+X6ffCf~f}f>OYQ:^f0O6pB212JQ:G!s3-9<g02?GfC!#O#R!%=N<!$L1:!$Iy87i!#MkC7EQ!%a],S:o!#NM':o!%6TGtQ1XQ7jQ1qf1!%ap%!#MS-f0fJfC!#8uG!#8o&2O6O4OB!s$%!s:$K!s+$!$@4A!%W5:!s+$MOBi2T3ZL!%>b$Ti2U3ZL!sH%Ui2V3RD!s3%Vi2W3BR!s3%W!%WcmK!%Wc77MO2S:p!%W^&!&Lt~!&Lt~!&Lt=7M!#N?$!#Y9'!%X$1:pO3S:!'J5$:r!&{V0FQ5k!t:1!}>2OQ5ap!%6x2!%nw'5mQ5\fy!%6Y+!tS%!#4v,7!'nL$5gQ2LQ5nQ2O!%oO&OOftQ44!&Fv8!%YQAi2X2d!sD%Xi2Y2b!s2%Y!$E9$i2Z1l!$@\$Z!zl%2112812ZfgfEfAf5f1O5Q5F!z5hC!'&c7~O2S:!'?A'J!z4~!z4T!#7@6!#737!z4,A!z43@f!%-l%!z09sO3S:!+PM$:tOMf0O7f0i2[2HP!wo$[i2\3ms'!s3$\O:i2]3_H!#:J$]!xi%!x9%n2011000010121!$JJ,!#4A$2!sLCi2^4DPOS!s4$^!sTE_3_H6!s3$!&;W%n21!tO?3!tuH4!tGE`3_H5!s3$`!sSEa3_H!{p%a!sSEb3_H!|K%b!sSEc3_H!|~%c!sSEd3_H!}/%d!vKCi2e3_H!s3%e!t$Ef2_H!s2$f!sR?2!sR$g4ROOM!sT$gi2h3FR!s3%h!s+$5i2i2H!#<=$ii2j2H!%ut$ji2k2fc!s2$ki2l1F!s1$li2m2t!xp%mi2n2t!w[%ni2o2t!w:%oi2p2t!vq%pi2q3s4v!s3$qi2r2a!{+%ri2s2a!so%si2t2a!so%ti2u2a!so%ui2v2a!so%vi2w2a!wA%wi2x2a!vx%xi2y2a!v7%yi2z2t!sJ%zi2{2t!sJ%{i2|2t!sJ%|i2}2r!&:r$}i2~2d!|s%~!s+$;i302dppB0130i314file!s4$1i321r!s1$2i334rsa!uK$33i342t!sY%4i352g!s2%5i363sp!tD$36i372lo!s2$!uv%=i381s!s7$8i393m!xK%39i3:4s0st!s4$:i3;1!wK$3;i3<1k!s1$<g02@Z!#6-?!#726!#6D~!#6D0Q1TOFei3=4GZFL!u&$=o").
Qed.

(** Case 0 from 0x16c94: gzputc(file, c); a negative result ends the call. *)
Lemma c0_tail : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre rest : list Z) cc
    (ra t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s4v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  gzputc_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) -> frm0 fc ->
  croom k r -> 0 <= cc < 256 ->
  implM psegs (gbind gops (gzputc gops gfuel r cc) (fun x => match x with (f, r0) => gret gops (f, r0 <? 0) end))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest)
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0 (wz cc) a2 a3 a4 a5 a6 a7
             (wz (dp + zlen pre)) (wz dp) s4v (wz 26) s11v (wz (zlen rest)) (wz (Z.of_nat k))
             (wz 79) (wz (bv_unsigned sp0 + -144)) (wz 67464) t3 t4 t5 t6)
        F (wz 0x16d4c) fc None m (seg_rom psegs)).
Proof.
  intros until fc. intros GZPC HW FRM ROOM HCC.
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzputc HW) as (ENV & GZF & STKB & AL).
  assert (ROOM1 : gz_room r 1).
  { eapply gz_room_mono; [| exact (proj1 ROOM)].
    assert (0 <= Z.of_nat k * 2 ^ 61) by (apply Z.mul_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia]).
    assert (2 ^ 32 = 4294967296) by reflexivity. lia. }
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply igb; [eapply (GZPC r file cc ltac:(unfold in_int; lia) ROOM1 (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW));
               [ exact ENV
               | split; [split; [exact GZF | reflexivity] |];
                 split; [rewrite gzw_small by lia; reflexivity | exact (env_wr_okf _ _ _ _ _ _ _ _ ENV)]
               | exact STKB | exact AL | exact FRM ] |].
  intros [r' rr] s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & (RES' & RNG' & STEP' & API')).
  subst ms'. cbn [fst snd] in ENV', RES', RNG', STEP', API'.
  pose proof (gzf_after _ _ _ _ _ _ (r', rr) _ _ GZF RES' STEP') as GZF'. cbn [fst] in GZF'.
  destruct RES' as [A0 _]. subst a0'.
  pose proof (mode_after _ _ _ _ _ _ _ _ GZF GZF' STEP' (hw_mode _ _ _ _ _ _ _ _ _ _ _ _ _ HW)) as MOK'.
  pose proof (hroom_after _ _ _ _ _ _ _ _ _ GZF GZF' STEP' ltac:(split; apply Z.leb_le; vm_compute; reflexivity) ROOM)
    as HR'.
  pose proof (gzw_sign rr RNG') as SG.
  replace (ret_pc (wz 93524)) with (wz 93524) by (apply bv_eq; vm_compute; reflexivity).
  cbv beta iota. rewrite GRET. apply implM_ret.
  step. if_cases K; zify_cond K; cbn [snd] in K.
  - (* r >= 0: the join *)
    replace (rr <? 0) with false by (symmetry; apply Z.ltb_ge; apply (proj1 SG); exact K).
    apply evt_done.
    eapply join_gen; [exact HW | exact FRAME' | exact ENV' | exact GZF' | exact MOK' | exact API' | exact FRM'
                     | exact HR'].
  - (* r < 0: goto exit *)
    replace (rr <? 0) with true by (symmetry; apply Z.ltb_lt; apply (proj2 SG); exact K).
    do 2 step. apply evt_done.
    eapply join_stop; [exact HW | exact FRAME' | exact ENV' | exact GZF' | exact MOK' | exact API' | exact FRM'
                      | exact HR'].
Qed.

(** Case 0, gzputc(file, c): the byte, or 99 with no input left. *)
Lemma case0 :
  gzputc_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 0.
Proof.
  ltac2:(KReplay.run1z (kr_t_HarnessCase ()) [] "#,[xp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g02B1g001IS10p,2Stp,3ptrp,2DSp,2ISp,2Clp,4gopsp,5gfuelg002Vp,8stack_ofp,4addrp,3zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&7dblocksp,7i!s0'3envp,5framep,5wr_okOFg003jS11!t[&2Stg004IS12g004lS13g005JS14Q!s%1g005oS15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g006TS1=Q12Q13Q!sP%>O1S1?O1S1@pB1000S1A!tP$Q1Ag0076S1BQ1<!s%%g007TS1CQ1<O1Q1=g0084!vp3O3O1S1DQ1B!s%'CQ1BO1!sl+!s%Mg009BQ!ut$9nS1E!uk$!uc&FO1S1GQ1<O2!uG'!ug$HO1S1Ig00:SS1JfRg00:mS1Kg00;LS1LO1O2g00;kS1MQ1Bg00<ES1NfEg00<eS1O!t3$E!s+'!t<&PO1S1Q!s2%R!sg$O0S1SO3g00=CS1T!ys@!yT%8GZ_STACK!y_u6clientfSfRfQfNfMfKfJfPfOfIfHfGg00>WS1UQ1BfFfEO3S1VOOg00?7f3O1g00@@!u23fVfKO5f2Q!uR~!uRPVfUfTfQfP!uV$SfRfLfKfJQ!uM%IfHO3!uJ$ASS1W!sk%fWfVfUg00AnS1Xg00BNS1Y!u@%Q1BO2O1S1ZfQfOfRO7Q1W!tD'!s_$TfUfSfQQ1XQ1Y!{2%!sX%[!sR&!t1&TfSg00BnS1\!vC5!uV5fMO6g00D@S1]Q1;g00DfS1^g00ECS1_Q1;fQO2S1`g00EmS1a!~R2Q!{a%bO1S1cO1!s$%S1dO2O2S1e!uB+g00FKS1fQ!#5P;!#5+ifTfSfLfMOB!tD%G[S1g!ye4MO4!sE%HoS1h!sE=JBS1ifSfQfNO3!s9%KVS1jQ10fSfKg00LdS1k!xe&JfIO3S1lO1!sf'N3S1m!#4$&!s7$TS1nQ1Sf0O2S1og00ONS1pf0Q!~J&4Q1:!vb%qO1S1r!vg%si201xpB0120S1tQ1l!t]$!zN,WfTQ1e!t`$OjS1u!t?$lO2S1vO5Q1WQ1pQ1SfKO2!s3$nQ1^fKQ1vO2fR!s:&pQ1vg00Q6S1w!t\'!#3w%x!s6$E!s%-5!xZ,yO1S1zO2S1{!t+-Q1^fR!}A-O2!uX-!s%8q!sy'!s$,S1|O1S1}O2Q1`!t'&M!uQ$NQ1`!sw$8O1S1~O2Q1SO3!tI$`Q1wQ!u%3FO1S20O1S2!t%%2S22O!s$@g00QSS23!#9v%0!},$Dg00RaS24O2S25g00SAS26g00TUS27!sQ$O1!{B6!#=g$4h!#=n,fNg00U_S28g00V<S29!#::&g00WNS2:Q1SfJO2S2;O3O9fUg00XfS2<!#5X~!#5XLYfXfWfV!#84%PfOg00Z;S2=Q1^fLQ!zA&!{~$KfJO3S2>O2S2?O2!sB%g00ZXS2@Q!uo,Q2;O3S2AO2O2Q2AOMg00[5S2Bg00\@S2CfIQ1]Q1;!yv$_Q1;fRO2S2DQ!#3w$!tV$HfGfFfR!sO%fMO2fEfDfCfBfAf@f?f>!si+fL!y:$5O1!t?$!sW%LO2f=!sI'!t+$E!s4&!u1%!s?%u!~M$O2S2F!s;'g00]KS2GfYO1!sO,!|E26O1S2HO1S2IO!zG+J!uK,2DQ!#6a1!sT%K!{x+2L!t{,!|`1E!s21!s%+9!|f5!tJ,Mf<f;f:f9OOf8!u?,kQ1S!sG%Nf7g00_;S2OQ1<O1S2PfTg00_]S2QQ10O1O7O7f0!#9w%!y+$Q1ZfSfQfT!#:e0ZfYfWfXfVfTQ!#:U0ZfWfVQ!#:PIPO6!xt3TO2S2R!xt&S2SfRfU!t-$Q!#9h~!#9h&WfVfOfPOB!t?$!#9c4PO4!s@$h!s@<ifVfTfQO3!s4$jQ10fVfNQ!#9O'MfLO3S2T!#9O%Q!#9J%tQ2T!#8V1ZfWQ2SfN!}6&2!v8$U!#8Q-N!#8Q-NQ2UO2fU!#8Q'2UQ!#7m3U!#7m1}O2Q2R!#7512RQ!#7,/2RQ!#6`B!y2/[fZfX!y6$U!y22[!yh%!y2IQ!y25UO2S2V!y2+WfSfV!y2~!y22XfWfPfQ!y2<Q!y2<!s@'ifWfUfR!y2/WfO!y2,NfMO3S2X!y25X!y22[fXQ2!sb$!y2%XO2S2Y!y2/O!y2/OQ2YO2fV!y2,Y!y25V!y27V!y23V!y22V!y2BQ!#<e,25Q26Q!#<KRRQ28!#9P/:!{b&S2ZO3O9fYQ!#<7~!#<7N]f\!{e$W!#Js%SQ!#<2$P!#<2/OfNO3O2S2[O!#</%Q!#<&1ZO3S2\!v]%\OMQ2BQ2CfM!{v3VO2S2]!#;x&UfT!#L$$fV!#;G%QO2!#Nf$fF!#<$&!#;x+P!#;x5PO2fAQ!#;m+[O!#;m0N!sR,Q2Gf]O1O2Q!#;;/]Q!#:t%2M!#=9$f=OOf<Q2Nf;Q2PfXQ!#9a1!#3;%]f\fZf[fYfW!#3;1^f[fZ!#3;JT!#3;4!|%$^!#3;'_fVfY!#3;~!#3;0[fZfSfT!#3;;T!#3;;!s@'ifZfXfU!#3;-ZfR!#3;+QfPO3S2`!#3;4`!#3;1^f[Q2_fR!z2'`O2S2a!#3;-R!#3;-RQ2aO2fY!#3;+a!#3;4Y!#3;6^!#3;2^!#3;1^!#3;B!xl+_f\f[!xlKU!xl5YO2S2b!xl+cfWfZ!xl~!xl2\f[fTfU!xl<U!xl<!s@'i!{z$V!xl/[fS!xl,RfQO3S2d!xl5d!xl2_f\Q2cfS!xl'dO2S2e!xl/S!xl/SQ2eO2fZ!xl,e!xl5Z!xl7b!xl3b!xl2b!xl@!#9#dV!#9#7RO2S2fO3O9f]!#9#~!#9#Oaf`f_!#59$!#H>%!#9#$T!#9#/SfR!#9#$gO!#9#9fO3S2h!v]%h!#9#'Q!{t3ZO2S2i!#9#&YfXfPfOfNfZ!#8N%UO2fM!#9;%!#9/%!#9#+T!#9#5TO2fE!#9#,gO!#9#0RO!#9#/a!#9#4i!#9#,!#OB%OOf@Q2Nf?Q2Pf\Q!#Kb6af^f]!~uKW!~u5[O2!u|,\!~o~!~o2_f^fWfX!~o<X!~o<!s@'if^f\fY!~o/^fV!~o,UfTO3S2j!~o5j!~o2bf_!v53\O2S2k!v8'V!z&'jO2S2l!#31-V!#31-VQ2lO2f]!#31+l!#314]!#316k!#312k!#311k!#31@!w|~!w|/`f_fXfY!w|<Y!w|<!s@'if_f]fZ!w|/_fW!w|,VfUO3S2m!w|5m!w|2cf`!w|3]O2S2n!w|'W!w|'mO2S2o!w|/W!w|/WQ2oO2f^!w|,o!w|5^!w|7n!w|3n!w|2n!w|>!#8,dZ!#8,7VO2S2pO3O9fa!#8,~!#8,Oefdfcfb!~U$]f\f[!#8,%X!#8,/WfV!#8,$qO!#8,9pO3S2r!v]%r!#8,'U!xw3^O2S2s!xw']f\fTfSfRf^!#7T%Y!#_>%OfN!#85&!#8,+X!#8,5XO2fI!#8,,qO!#8,0VO!#8,/e!#8,4s!#8,,!#KO%OOfDQ2NfCQ2Pf`!#8,0!~,~!~,,bfafZf[!~,<\!~,<!s@'ifbf`f]!~,/bfZ!~,,YfXO3S2t!~,5t!~,2ffc!x43`O2S2u!x4'Z!y$'tO2S2!#lp/Z!~,/ZQ2vO2fa!~,,v!~,5a!~,7u!~,3u!~,2u!~,?!va9]!va<!s@'ifcfaf^!va/cf[!va,ZfYO3S2w!va5w!va2gfd!va3aO2S2x!va'[!va'wO2S2y!va/[!va/[Q2yO2fb!va,y!va5b!va7x!va3x!va2x!va<!#5fd^!#5f7ZO2S2zO3O9fe!#5f~!#5fOifhfgfffc!}:$`f_!#5f%\!#5f/[fZ!#5f$!wB$!#5f6zO3S2|!v]%|!#5f'Y!xu3bO2S2}!xu'af`!#oN%b!#55%]!#Y+%!#o^'fN!#5f+\!#5f5\O2fM!#5f,{O!#5f0ZO!#5f/i!#5f4}!#5f,!#H6%OOfHQ2NfGQ2Pfd!#5f2!|j5_!|j<`!|j+ffdfa!|j/ff^!|j,]f\O3S2~!|j5~!|j2jfg!vs3dO2S30!vs'^!wg'~O2S31!|j/^!|j/^Q31O2fe!|j+31!|j5e!|j630!|j230!|j130!|j=!vE9a!vE+gfefb!vE/gf_!vE,^f]O3S32!vE432!vE2kfh!vE3eO2S33!vE'_!vE&32O2S34!vE/_!vE/_Q34O2ff!vE,4!vE5f!vE73!vE33!vE23!vE:!#4/db!#4/7^O2S35O3O9fi!#4/~!#4/Omflfkfjfgff!#B{$!#4/%`!#4//_f^O3O2S36O!#4/835O3S37!v]$37!#4/']!xs3fO2S38!xs'efd!#gF%f!#3V%a!#T4%!#gV'!#{3&!tb&!#4/3`O2fQ!#4/+!to%!#4/,^O!#4//m!#4/338!#4/,!#D8%OOfLQ2NfKQ2Pfh!#4/2!|N5c!|N+jfhfe!|N/jfb!|N,af`O3S39!|N59!|N2nfk!vY3hO2S3:!vY'b!|N'9O2S3;!|N/b!|N/bQ3;O2fi!|N,;!|N5i!|N7:!|N3:!|N2:!|N;!v%%kfiff!v%/kfc!v%,bfaO3S3<!v%5<!v%2ofl!v%3iO2S3=!v%'c!v%'<O2S3>!v%/c!v%/cQ3>O2fj!v%,>!v%5j!v%7=!v%3=!v%2=!v%8!#3Odf!#3O7bO2S3?O3O9fm!#3O~!#3OOqfpfofnfkfj!#@d$!#3O%d!#3O/cfb!#3O$@O!#3O9?O3S3!$/L$3A!#3O'a!xq3jO2S3B!xq'ifh!#an%j!~v&e!#OV%!#a~'!#rb&!tb&!#3O3dO2fU!#3O,@O!#3O0bO!#3O/q!#3O4B!#3O,!#Ay%OOfPQ2NfOQ2Pfl!#3O2ifmfkfh!|2/nff!|2,efdO3S3C!|25C!|22rfo!v?3lO2S3!$2['f!|2'CO2S3E!|2/f!|2/fQ3EO2fm!|2,E!|25m!|27D!|23D!|22D!|29!uq+ofg!uq,ffeO3S3F!uq5F!uq2sfp!uq3mO2S3G!uq'g!uq'FO2S3H!uq/g!uq/gQ3HO2fn!uq,H!uq5n!uq7G!uq3G!uq2G!uq6!~{ej!~{8fO2S3I!~{$q!~{~!~{Quftfsfrfofn!#?X$!~{&h!~{0gff!~{%JO!~{:IO3S3K!v]$3K!~{+e!xo3nO2S3L!xo'mfl!#\d%n!~J&i!#Lk%!#\t'!#l^&!tb&!~{4hO2fY!~{-JO!~{1fO!~{0u!~{5L!~{-!#@m%OOfTQ2NfSQ2Pfp!~{3!{z$qfi!{z,hfgO3!{w4!sB%ifhO3S3M!|'2vfs!v:3pO2S3N!v:'j!|''MO2S3O!|'/j!|'/jQ3OO2fq!|',O!|'5q!|'7N!|'3N!|'2N!|'7!uX5jfiO3S3P!uX2wft!uX3qO2S3Q!uX'k!uX'PO2S3R!uX/k!uX/kQ3RO2fr!uX,R!uX5r!uX7Q!uX3Q!uX2Q!uX4!~[en!~[8jO2S3S!~[$u!~[~!~[Qyfxfwfv!~_$qfpfo!~[&l!~[0kfj!~[%TO!~[:SO3S3U!v]$3U!~[+i!xm3rO2S3!$:r&!t?$!#YY$r!~&&m!#K?%!#Yi'!#g4&!tb&!~[4lO2f]!~[-TO!~[1jO!~[0y!~[5V!~[-!#?y%OOfXQ2NfWQ2Pft!~[3!{a1lfkO3!{^2zfw!uo3tO2S3W!uo'n!v|0mfl!v|%X!{g/n!{g/nQ3XO2fu!{g,X!{g5u!{g7W!{g3W!{g2W!{g5!uB/{fx!uB3uO2S3Y!uB'o!uB0nfm!uB%Z!uB/o!uB/oQ3ZO2fv!uB,Z!uB5v!uB7Y!uB3Y!uB2Y!uB2!~%er!~%8nO2S3[!~%$y!~%~!~%Q}f|f{fz!~,$uftfs!~%&p!wg0ofn!wg%\O!~%:[O3S3]!v]$3]!~%+m!xt3vO2S3!$9`&!t?$!#WS$v!}P&q!#Iq%!#Wc'!#cO&!tb&!~%4pO2fa!~%-\O!~%1nO!~%0}!~%5^!~%-!#?#%OOf\Q2Nf[Q2Pfx!$&|2!vY,z!uU3wO!$&R'q!v_0pfoO3O2!{E/r!{E/r!sT0qfp!w5%_O2fy!{Y,_!{Y5y!{Y6!tZ%xO2S3!$\523`!{c2`!{c3!tn+s!tn/s!tn0rfq!tn%aO2fz!tn,!$;C5z!tn<yO2S3!$5_23!$5_13!$5_0!}Qev!}Q8rO2S3c!}Q$}!}Q~!}QPp+01Bp+01Ap+01@f~!}^$yfxfw!}Z&t!w[0sfr!w[%dO!}Z:cO3S3e!}Z%e!}Z+q!{'3zO2S3f!{-'yfx!#U^%!{T&fu!#HP%!#Un'!#`z&!tb&!}Z4tO2fe!}Z-dO!}Z1r!}Z0!un$!}]5f!}]-!#>%%OOf`Q2Nf_Q2Pf|!#<`2!{'$u!{'/v!vN0uft!vN%gO2f}!{',g!{'5}!{'<|O2S3h!{'3h!{'2h!{'1!t_+w!t_0vfu!t_%iO2f~!t_,i!t_5~!t_<}O2S3j!t_3j!t_2j!t_-!|bez!|b8vO2S3kO3O9!x@$!|e~!|eTFp+01Ep+01Dp+01C!|o'}f|f{!|k&x!wb0wfv!wb%lO!|k:kO3S3m!|k%m!|k+u!|k3~O2S3!$47'}f|!#SN%~!|:&y!#F`%!#S^'!#^>&!tb&!|k4xO2fi!|k-lO!|k1v!|k4F!|k5n!|k-!#<k%OOfdQ2NfcQ2Pp+01A!|n3!{$$y!vD0xfwO3O2O2!sW$!{$+!sI/yfxO3O2!{94!#5D$!{<:!su&S3o!{?3o!{?2o!{?/!tL5zfy!tL<C!tL?BO2S3p!tL3p!tL2p!tL+!|ce~!|c8zO2S3q!|c'F!|c~!|cTJp+01Ip+01Hp+01G!|m1!#:h,!|o&|!w`0{fz!|o%rO!|o:qO3S3s!|o%s!|o+y!|o2!t?$O2S3t!|r&!tK,!#Qk$!sG$!|J&}!#EZ%!#Q~'!#\>&!tn&!|{4|O2fm!|{-rO!|{1z!|{4J!|{5t!|{-!#<4%OOfhQ2Nfg!|{&E!#:k5!vK-|f{!{,<F!{,?EO2S3!$4{23!$4{13!$4{+g00a2!{/a!wF$!{28}O2S3vO3O9S3wp+01I!{5~!{5TMp+01Lp+01Kp!{D'!#6=$p!#930!{5%p!{@$!wk/~f}!{8%x!{8;vO3S3y!{8%yOMS3z!#3=1!v5'3zO6!{V&|!{V6FO2S3{!{V-!tl%!#D^$!sG$!s[%p!#6E$!#Z[%!{_+!sx+!u:&!{\3!s=$O2fp!{_-x!{_2}!{_4M!{_5{!{_-!#:~%OO!#{]+O!$x%0!$x/-!s;120O1S3|O1S3}!$x-+S3~!s,$40!s:-41O2S42fj!|g&H!|g,!wN%!%5y~!%5yNp!z15!#6E+!z+,!#6c+!#6T,!z/%!wm$f0O3OO!#h:$!sV+B!#h@'!sU$f1!#hC&!#]'/!sP$f2!#]-$n!x}&D!{9/!tE$f3!#=y+KO2!#4I1!sZ$f4!#4L'g00bDS43!{7$3!#3PdH!#3P75O2S44!#;\&O!#3M~!#3MRSp+01Rp+01Qp+01!zC$!#3a6I!#3M+F!vo3Ef5O3O2S45!#3P944O3S46!|j$46OM!#34&p!#;2+!#37/LO2S47!#37%S48!tY1!#=A,!sS$!~d,GO2S49!#GO&!#QD'!#3F-F!#3F-S4:!sc,FO2S4;fv!#3L+!uF%!#3L,5!#3L3!%&u$4<!#3O/47!#3O%S4=Q2M!#4x&OOfqQ42fp!~J&N!#<3,3i214DLENpB1121i223DLO!s3$2i234DRNG!s4$3i244DATA!s4$4i252HW!s2$5f}!#33~!#33R!#:9;!#BR+!#Bk+!#B\-!#:<%Q1X!yS$!#360!sY$A!#36/@!sP-!#3<8A!sH-!#3B,C!{-3B!sN-!#3H%J!#3H7C!sO/!#3N&cNS4>!#3N3g00ddS4?!#3SC!%:/$Q1BO2S4@!s`$2CIS4A!#45E!#4-+G!{E$E!#:<,PO1S4B!#9e&CO1S4DO8Q4@!t?+!t/'Q25O2f0g00g@!t}E!uQ$hKS4EQ1DQ24f1g02DXf0Q1SO2O4O7i262x0i271fi281rn2001126000120127128!%A:%4F!#5q$N!#5q~!#5qR!#5l1Op!#5l5p!#8B$!#5q&E!#9b3!y@/S4GO2S4H!sK'!s@&2S4IO2!s5+MO6!#5q%B!#5q5KO2S4J!#5q'!tY2!#_q&!sP$Q4;!#5_0!#i<&!t{,!#5a-!#6F,EO2S4Mfu!#5a,!u0$!$Mq&4IO2S4O!#5`/R!u@%P!#5`0J!#5`'QQ2M!#CX&OOS4RfpQ42fo!#5c%M!#5c&g00iKS4SQ1H!{244!s51!#Bf4E!sG-!#B~1!s8$4BO1S4TO1S4U!#Bb+V!#Bo-W!s3,!s$9S4Xg00inS4YQ1HQ4XO2O3S4Zg00jag00kMQ4SQ!}@%2!sV$[Q4Y!s7&!t,$2O3!sI'S!sA-V!sA-3Q1QO1S4\!#EM5!u6%]!t`/^Q4YQ4\Q4^!t[%_O4S4!$ES$6O1S4aQ2Bg00l?S4bQ1<Q!s+@g00ll!%>\$4cg00mYS4dQ1<fqO2Q4cO4Q!s5%xO2S4e!s8/~O2S4f!sr'c!s<%Q4O!s^&S4g!sQ'!zu$O2S4h!tN1!sZ+M!t:1|O2S4i!sL32!sL'S4jO4!t&/BO2S4k!uX7!sb&fv!sa+l!tB';O2S4m!t34J!sP+n!t1/AO2S4o!u592E!sZ+p!t>&zO2S4q!tT3s!sN+rO4!u9$2P!wd=!s\'w!s\+s!t^,!~x$t!vg4P!sR&!u1/!}u$u!t&9u!t&+v!s8&{O2S4w!sN3t!sN+x!t',Q4KO2!u0>Q4L!xF1}O2S4y!sL4Q!u'6@O2S4z!s}:N!s}1yO2S4{!u%3r!u%+|!w3%O4fpQ24!{Z%n;S4}Q1;Q!#5/'1SO2S4~O3S50!s9'!%Hq7!#3w-EQ!#O[-!}W&5!s1-2O2S53!sv940O1S54!sS,5O2S56n010!s#$20000S57!#654O7g00nhS58Q1=Q1IO1S59!un$IQ4ZO2S5:O2Q1MQ59g00oBS5;Q10Q42O2Q5:O3dS5<Q58Q24g00hkS5=O2S5>Q1M!s9$10DS5?Q4ZO1Q5=!sU$@Q!t:&Yg011DS5A!#@K$5BO1S5CQ4dQ5BQ4EQ!s?$Q4`Q4aO4O2S5D!tX&Cg0120S5E!s~&D!s~$Fg012aS5G!w]$144S5Hg015<S5IQ2B!|+=!s+%|Q4{!xy&zQ!#3w$t!yK4m!sH&yQ!#3?2CO2S5J!sW1!|s&Q49O2Q!~c%!#3a'pQ4wQ!{i%!}sE!#6'$S5K!t>,LO2S5L!{64<!{g-!#5y'lQ4iQ4v!|}/8!|}B:!{~+!#7=4=!t2-!#4v9!#Lk,!#OU,!#GM0!t0+qQ!#4s&O4fqf0!#LW72i291ypB0129!}1%Q!}+'g016CS5MO3g016hS5N!s>$2g017MS5OQ4\!s7$_O3O3S5PQ!sG'!#?|&aO2S5QO3S5R!|@-101Q57g0188S5SQ50Q41Q52Q55Q4aQ4\Q4_!{0$BQ!}Q%T!s4'!}2$UO9O4Q50Q24!|,%f0O2S5V!|#%Q50f0O3S5W!s3$WQ!#VH6!#IsF4@!sP$!#IcPKQ!#IA$!#Gc%R!#Gc~!#GcRVp+01Up+01Tp!#Ve&!#Gm+Np!#Ve'!#Gc+I!z#3H!z#,S5XO2S5YO2S5Z!#EV$5[!#GY-S5\!~{Fv!|P$cO4Q5J!~{$S5]!}B,NO2S5^!{p>p!#<&%5_O2S5`!~+&a!|M$!#3N1FO2S5b!}R:q!s`&!t'4JO2S5dO2S5eQ!#?T0EO2S5!}z+p!~-$sO4O4S5g!#4#Dw!t?&h!sw,OO2S5i!~O9!#IH$VO1O2S5j!#<z5MO2S5k!t54!#6w$S5lQ4zQ5K!#4W,!#L74!tN$m!#L7&5n!#4w@!#K~-I!#K~+S5oO2S5p!#42'k!s_;Q5m!#KQ&5q!uH6DO2S5r!tK?5Y!#5B,yQ4l!#5@$S5sO4S5tft!#4}$f1Q53Q!#=J4ufs!#5e%Q!#[>0:1KpB112:f1!#3['g019OS5vO3g019oS5w!#;S$:MS5xQ5Mg01;aS5yQ13!#LB$5zQ4SQ5zQ4DQ4Y!s/%O2O3S5{O2S5|O2!u?$MQ1<f!#@Z&4!uj$}O3i2;1bpB012;S5~Q!t;$!wx-SQ5!$wN$5~Q58Q1<Q5}!#^W+!xA&Q4~O2S60!sR&g01<IS61!sd+6g01=dS62g01>LS63Q5MQ5OQ5z!vz${O3O3S64g01?8S65!sD$z!s>%6!u-%Q64Q5}Q1<eO3Q!#Y`$5\Q!w?$53!v{5Q!#PQ8!s//!#P6:!s%-4C!#CL,66O!#C_267!s958Q!#P$$68!wH$69g01@NS6:Q63!#P%,0O1S6;!#Of+!sq$!#P%8!tG$2O3Q5{O4S6<Q4a!#5C85]Q!#4o'5a!z}&5}O2S6=!#4Q&5bQ!#39&5sO4!$QD+!#Pw,!#F-,6>O2S6?!z|7S6@Q58Q!#E>'69O2S6A!#E>&Q!#E9$53O2Q6AO3dQ!#D~&Q5?Q69!#Dy&!sj$!#D^3!u\$O4O2S6B!#D^&Q5E!s^%6BO3dg01A:S6C!zl$<Q5HQ!#DOGl!}t$cO4Q5r!#DO$!#5]+!~V'5!#R5/0O2S6D!#813GO2S6E!wF1h!#7x2KO2O2S6F!#7u$!#8`+p!#5y+!#7eD!#:R$S6G!tK,PO2S6H!sJ-!#7e3!#Vh$!#5@'!y-,cQ4oQ5l!#7D?!t,$I!#7D%!#7ALJ!#7A,6J!#6-+!#Gx+!#7>36I!#7>%!ty-f!t8@!#>c0I!#>c,6KO2S6LO2S6M!#Fw-sO!#Em&uQ6?ft!{1&R!#En0<1tpB012!#3p%f0O5g01BMS6N!#3s%6@g01C\S6O!$$+&!#:/%2GQ1KQ1L!|@%!v[$QQ2=Q6Q!sA$L!v/%RO3!s^&5oQ2=Q5o!#Pq$6SO3g01DGS6T!s|$B!sM%O1Q1Bf0!#dR$!s9-Q1Bg01Dl!s9%f1f0O3S6UO1!#G}$!#e&%6VQ6QQ5og01EJS6W!t$'!s%/^!t/0!s19^!sS&58!tF%F0S6X!tT+FSS6YQ1^!tT$2O4O2i2=1m!sc$=i2>1n!s1$>S6Zp!#c+&I!sr%!s1$O2Q6!%be'g01G7S6[Q11!ts,2G!vb$!tk91!#H{%2Gf0O1O2!ur'\!wV'!t%'!sN&!z]-]O<OBS6^Q6RQ6SQ!v?82=!v?E!sJ$!v?+Q!v:'Q6YQ2=!v5,!v0%!v'%!w_%Q6^!y4'Q1SQ!umN6\Q1LQ1S!uK'!y[$_O<OBO<g01G\S6`Q!#g=$V!zW+2Q1n!#C`+!v$/aQ6T!tJ'J!tD$ng01HCS6b!si%!s\,!w4'!s6&O2!w-46]O<frO4Q6ag01HeS6c!#4<%Q1nQ1S!#4L-g01IJS6d!#3A%R!tr%!#JK$J!s3'!%}N$6e!s4'Np!#xC$RO2O2!&>V$!s+%g01J;Q1xQ1zO2S6f!$GI$Q1xO2S6g!se'z!#r0%SQ1{!sf'S6h!s/'i!sN'!s\$jg01JcS6kg01K?!t&%f1O3pB0000i2?2Ha!wZ$?S6lQ6jQ6k!sf'{!tk-!sF$mf1Q58g01Kcg01LI!t4'O2Q6geS6nO1S6oQ6h!wN$Xg01LjS6pO1Q1CQ6p!|+$MVS6q!~R$O2S6rg01N4S6s!~w$g01NRS6tg01O6S6u!s;'OaS6vg01P@S6wQ6wg01P`S6xg01Q@S6y!}~%QkS6z!s1%RNS6{!tS$5O2S6|g01S1S6}Q!|N1~O3S70g01STS71g01T;S72Q1BQ70Q!sT&SO2S73O3O4g01T^S74O7g01U>Q!tn&Q6xO2S75g01U`f0f2!#Sk$Q5v!#>2$24g01VRf0f2O2Q5v!#>5$W>!t+%f1O3O4S76i2@4__ffpB212@i2A8__varmap!s8$Ai2B5__wit!s5$Bi2C4__x!#6-$!$04$!#7u%!&6x%!uY%77Q2=Q77!#u$$3!x7$Cf0p+01PO1i2D7__arith!s|$Di2E6__sat9!s6$Ei2F!s6%8!s6$F!s<'G7!s<$10!s7$Gi2H4cstr!s4$Hi2I3HK!sA%IO4!#9^3g01W]S7!#WH$XO2!tw%9!tw$9Q2GQ!sA%!#sb'!#Dg$e!#9n&ZQ5[O3S7:eQ7:g01X=S7;!t0,JQ6LO2S7<!~D$!#Wl~!#Wl+M!#Wl0T!#Wl~!#WlRXp+01Wp!#Wv/!#xe6Nf0!#W3+!#EZEsQ4f!#AP%f!#EZ$!#CR+!#A&&6F!sH%!#I0+!#D''HO2S7=!sW0!#DJ&!#EP+!$:%$4nO4Q!#E|+p!#D&+!#EMD!#GM$S7>!tH,QO2S7?!#Bw8!#8#$X!#EM1!#H&&5hQ4kQ5c!#EM?!t,$@!#EMSK!}k,!#EJ,r!sY;Q7@!#EJ4b!t5@!#EJ0J!#d09!#IH+O4fvQ6?fu!#EA%S!$Fo-i2J1zpB012Jg02E5S7A!y~6!#^v+!z08p!$6g5Q6K!th'Q4Dp!$CX:p!$_[-!#~`%Q6M!$uM'uf!{c%f9fpfoQ!#?2'W!#?26W!#?2/7B!#?24Q!#?,$W!sW-!#?,-W!#?,<sO4S7CQ7BQ!#?'$X!#?'1!z&$S7DQ!#?%$K!#>i$7E!#?++KO2Q!#>y1M!#>y5S7FQ6fQ6iQ6lQ6mQ!#<v%XQ!#<n1Z4S7G!#:W%!#<d'ZRS7H!#:o+vQ6w!s%$xQ6t!s=9yQ1BQ73g01[6S7I!#;t%4DO2S7JO4Q74O7!scBJg01[]S7K!#<Y&rO2S7L!sc&O7Q75Q76!#;V$!#;J$!#;A$!$Me&S!t=$Q1pQ4D!sc$O2f!#9l$D!#:F$!#:R-!#:G$!#:?$!#:8%YQ2=Q7<Q4IO2f0O6i2K1!sB%KO4OBi2L3sf!s_%L!{Q$:!#]s'Q5=O3g01\DS7M!#jP~!#jP4J!#9b0Q!#9b~!#9bR!~S7!~I8!#jP+H!#4G2G!$35/7NO2Q!$2z4!#:<Cx!#gW&Q4k!#Xp%k!#5t=!tX$!#5\/!#\X&!#Tv05lQ5`!#XV%!#7B'p!#dz-!#:/85c!#Wc+!#9i7U!#9i1!#vM&5K!#UT+!#9i;NO2S7O!#9iSH!#9i6!#vE+!#9i4O!#9i4J!t5?7N!s~-!#xE&O4O4fsQ56fr!#9O%P!#gs-Q7;!#Gc$Q24Q24p-0f0Q6kg01\cS7Pn0112;!#ha&i2M1e!}Q$Mg01]@Q5=f0O6Q7PQ7MQ7Pf0O2!~/&!#Qs$:!sf&1!#vS$f0O1!sF$:i2N2b!#3C$NOBQ!$L|lG!$L|6!$;>,7Q!$M&&!$>7~!$>7~=Q!$=e'!$La07QO3S7!&%r$7R!}o+!$;<:O7O3!x;%!#LC$!wx%3!s+$4!s+$5Q1!&ie,!$I^~!$I^P!#@a1!vA,!$Uu+!#5R+!#@X,!$Gt/U!#^F'!$Ie0!s`$E!$Ie/!s_&f2f1!sT$!$Ii8E!sL&3!$V/$!$Im-G!#6s2F!sR&4f!sP$O!$Iq%NO!$Iq6G!sS&5f4!sS%!$Iu%1]\!tR%f6f5g01^!#NT$!vA$H!sZ&6f5O3S7Sf2O5O5!sR$O1g01^_!ue&!z7$J!ue0I!sb&7f6!ue%S7!&1;'Q1]Q1>f7O2S7Ug01_nQ6JO1S7Vf4Q58Q1@g01a6Q1?Q7Tg01a!&1u+!$L$$!#Bz27DQ7EQ!#B&FQ!#A}1!#AaBQ7IQ6~!#AQ&!#@j;!#Cm$!#7?&!#@_N!#u0%7VO2O;Q1MQ1=!|<$?O1S7WO1S7Xg01b4S7Y!w3'Q7!#_C+4Q4dQ7W!w3$?Q7UQ1X!sb&Z!y$$3Q!#gZ'!#gR%K!#TX$!wD%[O1S7\O1S7]O1S7^Q1^Q2GQ!s>%_!#\{$7`!#ge'1!sG$7_!#HG-a!s3/bQ!sT$!#guF6VQ7^Q7b!#b^Q7]!sZ-!s]+K!s]+Q77!sS%S7cg01c9S7dQ7\Q7a!s[<7cQ7dQ7[Q7!$0_&7_O2O<O<O<Q7`Q7`!s='`O2O<!#K^+X!#K^6X!#K^0e!#K^;X!sW-!#K^-X!#K^<tO4Q7e!{_&Y!#K[1!&a#$6c!xN&9O2S7f!sJ-Q7f!sH%dp!#KT'!#Kw+M!#Kw4O!#Kw5!|p7B!|s46r!|nI6zQ!#`E%~O3Q71!s7&6|!#J{&!z>$gO3S7h!}:B!#_94Q77!wO,!#_I%!sv$i!#_9+!#]O'f?O2O1!#??%!}o<i2O5cstr!~>%O!}~/!#^q'!#^I+!#Td,UQ1Bf8f7O3O3S7jO2O1!|8$!#^^&!#7S$7j!tw$!$`C%7O2!#e~$3S7keQ7k!z7,Y!z77Y!z71l!z7<Y!sW-!z7/Y!z7=uO4Q7l!z7&Z!z72Z!z71:O2S7m!z70m!z7-N!z72N!z75P!z7fg01c]S7n!#R~VQ7IQ6|!z/&S7oQ2OQ6wO1Q7oO8!z?Fo!uD%f!wN$p!#kT,!z00@O2O1f5!#Fk%!#8{@!z%0!vJ'!y<$8O2O2S7qeQ7qQ!$`V5!#R2|Of:!#R1,V!#G/~!#G/RZ!{5$p!#dw/!#]m7!#R1+M!#Ag2L!}l&:f9O3S7!%=Z$7sO!$m@%f9O2O2f9!$^5,J!#OL5SO2S7!%%i&S7u!tN1!%'\1S!#R6+NO2S7vp!#_'9!to$!#_0&!#P,/M!#P,-S7w!sx,MO2S7xf}!$^Z+7sO2S7y!#bI/7!&~$$7z!#RG/!~@$S7{!$^b/7!%&N&S7|Q2M!$`?&OOfxQ42fw!#JI%U!$5/+Z!$Mc$!#U`D5lQ4o!#hT%E!#Q]27zO!$;M4RO2S7}!#R687x!#eq'f!#iI'h!#Sw9!#j=$S7~!sc'vO2S80!$@d%!$Vz'pQ5JQ5hO!#iFGz!sz%81!t~,SO2S82!tx4{!uQ,!#id'7>Q5rQ6G!#VL,7u!#V/@7!$Y_&!#h,,!sB+|!t2-=!sf:y!#UX'!#jY&O4O4fx!$Lh/7zQ4~O3S83!$>x784!xr5O7Q5<Q5@Q5FQ5GQ!$5TL5cQ4k!ta%!u',!#jJ;f;f:O3S85!z]$86!uh,8!vV2cQ80!vH,!y2&!$S~0!w}'!|Y,OO!#oH'!y^,p!wl,!y$E!{C%S87!y$,TO2S88!uQ9!}<%[O!#\]/!{U+7~Q5fQ7>O!#\]>!t,$9!#\]SN!#\]6!}J5!t>+89!#\]3!$`?9!w|5!#4n$85!#oC0!|v-O4fyf0fx!yl&V!$5]-pB!$TH37zQ5MO3Q5PQ!$S_384Q5SQ83!$SZ6TQ!$SD%83Q24Q!$S:'!s|%86!{\$f0O!sD$!sA/!zF5=f<!uD%!sZ,!#hF~!#hF3Sf>!#=:,Z!#=:~!#=:R!yu$]p+01\!{C$p!#{=9T!#=:+Q!yD3P!w,&>f=O3S8:O3O2S8;!#=:'=O2O2f=!#hMH7>Q5!#{c%!$h]4!xI/8:!#3]$<!#9~5VO2S8=!{W>!u>$!{D,4u!#i''^!}J95J!#32%>!sm3R!#45+!#jF+pQ6EQ81!#45G5r!t%&?!u7,WO2!ur9!#42$^!#420!s]+UO2S8@!un4!#7Y$S8AQ7=Q87!#4P?WO2S8B!#4PSQ!#j/7h!sY;Q8B!#j/4L!t5?8;!#4;,bQ7~!#4;'|Q5uf{!#4<%Y!#dA-!$Rw1!~};<f;!~}-S8CQ5vO3Q6_!#O}&SQ60O3S8DdS8EQ8DQ5wQ1BQ60!sD$!$3m%dAS8F!$R+%!t25?f>!{}%G!zt%Hf0O2S8I!t9$!#~K$f1Q1Sf0!$Qg$24Q!st+!{I$!#@:$J!ti%!$1'$8H!tN+Q8F!%%q%S8K!sz/0Q1NQ8G!'@T,:!#El%8Lg01d^Q8GO1S8M!tE/8L!sq&N!t=%1!#ZH$W!t:,1!u5%O!sF&MQ!#e%&S8P!#|B%8QQ6U!sX,2f1O2S8R!sX$S8S!#P^%8S!sd&3f2O3S8T!$<{'f8!t4%f1n20!#9,&12!s-%!#\y$!$AF&!tn%8Q!x^$=!s+$>!up%!wI/Af@!#eH$!'Dh@!s%~!s%:|!$U[2!s$sS8!~w$V!$;:%S8!%LM&!s9$O3S8XQ!#|z~!#|z6WfB!#;Z,^!#;Z~!#;ZRbp+01ap+01`p+01_p!#;d/!#R4,!#;Z+U!#;Z2T!z3&BfAO3S8Y!~[%Z!#;Z'AO2S8[O2fA!#;]H8AQ4u!#5T%!$eM9!#;]%YO2S8\!#8m7ZO2S8]!#6d=p!#9:&^!#6i'k!#;`&!#O>2!se'6E!#9T%_!sp3VO2S8`O2S8a!#;f$!$8I+pQ4tQ8?!#;fG7=!t/&b!u@,[O2S8c!u~9!#;i$b!#;i9Y!#:r2cQ5b!t/&d!#9z,c!#?m&S8e!#;w?!tY$f!#;wSU!#Uy/8g!w7+!$$z91^Q8f!#;z3!$>64!#;z/Z!#<z/8>!#;z&p+01AQ53p!%\_$Pp+01]!$#121BQ8!#tD$!#;L$Nf0Q8U!#:%$!#9U,^Q8[!#cx,8hg01fX!{b+!$eV%BQ1NQ8h!sg,!t0&1N!#eA+BO2S8i!sr/j!sV&!tR&!#;%$!tJ,8jg01goQ!sN$!#en+c!#en6c!#en/8k!#en;c!sW-!#en-c!#en;!vd$O4S8lQ8k!#et%d!#et1d!tE%m!#eU%W!$9b$8n!#eX+W!#eX4Y!$9b68o!#e[0d!v_,G!#:|%!uZ&p!v\&!sx$8p!s1,!s<,!wE/IO2S8q!#ks,8U!tK3f2Q6nO1!#fu&BQ1UQ6pg01hRS8rg01i>S8s!$On$igS8t!s1%jP!sR$a!th+ug01k1S8v!s>$K!wv+1S8wO2O3Q!sk$Q!sF,!$^A$8x!s9'LO2S8yO3O3g01kZS8zO2!#hU&O3!$<a,lFS8{!sr$!s+$!$R]$!}$$|f2!#y}&O4f!#z1'O4!#pC'!#i,9!#hX-!#iOU!$R{%6O2S8}Q71Q!#pc+!s}_8}Q7Kg01ldQ1BQ7gQ13Q1yO1O3!t+4H!#kTZ70!$?DH0Q!$??'!yZ$!$?<&O8O8!#l%Bi2P4__x!#VH$P!y}'o!#E:&Q1^f1!#sH$8~O3Q1pf3!%fg/SQ1^f3!{m-90O2Q1pQ90!{76!#m+-!s+$Pf0!#=a2]Q2>O3O2Q2FfAfBfEO5!#mB,G!#mB4i2Q!$TR%!#tw$Q!#mM-!#5h,8j!#5`$!#4g'd!#4g6d!#4g/91!#4g;d!sW-!#4g-d!#4g?AO4S92Q91!#4g%e!#4g1e!tE%3!#4g%X!#s>1X!#4d4Z!#s>Gp-!#MT$!#sA1!}c/!}H&f1Q6r!}YQ!#{5E!}=&PO2S94!#{@'73!}Bg!|<%94!sr2g01mG!s]7f3O6!|$GR4__p!$7H$R!v^'!y`$!$\S$3Q7pf3!{?:Rf0Q7PQ2Ff7fAO4!{$-!$/AA!s+$:!s+%!#u|%!s4%K!s@/!s8'!$Hy,8CQ5=O3Q!#S99Q8I!sF$!#R[9J!sc%!#RH5K!s]/0Q8LQ!#Qt-N!s^%1!#Qi1O!$JU&mkS95Q8PO1!#<>%96Q95Q6UO!#U}&8R!sR$S97!zz&97Q95Q8T!sY'g01nD!#QSC!$pW%!tX&96!wL$9!s+$0Q8W!sy$XO1!%%f%5xQ8^Q5yQ!%&i'!}_'!%&n$!#D[+3S98O2S99O!%&s'=!%ME$9:Q1=Q7WQ9:Q!$3n'^f0!$3m01<g01neS9;Q1>Q1;g01oPS9<!s1$209S9=Q1>g020WS9>f0O1O4O3S9?O2S9@Q2Pi2S2bsn101!ug%21112S00!t''21WS9AQ1]Q1>fCO2O1S9BO2S9C!w|&;S9D!%+U1p+01UQ99O2O2Q!sD%7XQ!$5k-!su%!sn$EQ7ZO3S9FO2Q7XQ1MQ!up-f0Q!tt$!tn69CO3i2T1o!tT$T!tQ&9AQ9EO1S9G!vm&9:Q6DQ!t|,Q58Q9:!#H#%9GO2S9HO2Q!v^'Q!vY$Q!vT$Q9>Q9F!vP%g022`!t%$O6!wU,]Q8g!wV,f:!'DG3Q8^O2!v$'61!v7-6!%?X%8^!%-x+98O3S9IO3S9Jg0247!sD$z!s>$!{z%9:g025N!tM+9J!#8Y'7WQ9?!uZ$SS9KO5S9LQ9H!$/5%9:Q!s5$Q9:!%/X+!#Ur~!#Ur,XfC!#Ur,_!#Ur~!#UrRcp!#Uw4!#j]1!#Uw$!#Ur+V!#?72U!#Ur%CfBO3S9MO3O2S9NO2Q8iO2fBOMO6S9O!#Rr<!s+$8>Q4h!#QX$9PQ!%'S:!tI%9M!#PE/S9QQ!#SD+!s]'8a!st&RQ5^!#UL&!#wP1!#T2&!#U;+WO2O2S9S!#U8%!#U{'pQ5LQ!#SA$S9T!#w2D!#X'$S9U!#TY+\O2S9V!uN9!#NR,!#Rl+!#X&'8_Q5kQ8d!tL%W!#Tj;!t0$X!#Tj'S9Y!tl:!#Tm3V!#if6!#Z8;^Q9X!#Tj0S9Z!#X_/!s]79NO2S9[!#Tp'!#Y$$S9\!uM%]!#Tv$BQ56p+01A!#Tv%^!%9yA!s%+!%9y7EQ!%`i-!#au%9^!s95_!%9]%9_!#:2$`g026eg027QQ5=!%9<%!%9W-!sk$!sQ$a!%9},IO1S9b!%be,]!sL%Q98O5S9c!$-#;!{%/9RQ9C!zp$S9d!zs%!z1'9]O4S9ep!%iF-!%9`-!%X;'O2S9f!vf8O7S9gQ!%9`-9`O2S9hO!%9`16O2Q9h!%9`29`!%9`@!uZ$O4O2S9iO!%9`,!s^$9iO3dg028=Q10!t_'!tl%!#8[%`Q9IO3!#7z'9KQ9BQ!$'X$1Yg029WS9jQ1AO2Q4EQ!s1$g02:@g02:i!w;$<Q9af0!}S=!|`%?Q4t!zx&kQ!$qz:!#k5-DfCO3S9l!#4$/Q!~-,!sf'9S!s}&m!|N$!#3}%8!x[1U!#3}2X!}f%n!#3}$!#4T+p!~W/o!#3}D!#6@&p!#3}+]O2S9q!uW9!#Mh,!#3},!zF'8bQ5^Q8_!tL%r!#3};!t0$s!#3},t!tl:!#3}3W!#3}6!#8J;^Q9s!#3}2u!#fI5!x3<!#5@$9!&d9$9v!#5@,!#8&$S9w!ub%xO4O5p+01C!zV&56Q5QO3!}-%2P!sC%_!%48'0!$38%9gO2S9yf0g02;YQ9yO1O;!#?S%9OQ!}o'!}P:!%H3H!%H67!s>2E!s%4y!#5G2z!s3/{!sD1O1S9!#q|3S9}!#5z&}!#5O$~Q!%HT-!%qO-!sd$!%HL,OQ3|!#Ir$!sF&{!sF,!#J+$9zO1S:0!#J=%:0!t0$:1O4S:2!$=4A!#>m>^Q9N!+2T&5!u<$:3O2S:4O2S:5!{Z0!#6i-S:6!#6l':7!#6l8!wB-!&9B$O1S:8!vN+2S:9!#6~9!#6{0~O2S::!#6{19fO2Q::!#6{3~!#6{@!vJ$O!uS$;!#6{/~O1Q:;O3dQ!%IXL!#5o16D!}%%:<!#5N-9m!w7&!#M9'D!%05$!#:^$:=!#5T$!#4j&9x!#=|$CQ:!&U?&!v<$_!$643<Q62Q63Q9[!#J=+:1O3O3S:>Q:5g02<kS:?Q1<Q:>!#4D1Q9[O2Q:!$%<$:5Q65!sn$z!sh$Q61Q9N!sD%6O5!}U,!xX'!x#:!}UC4!s;=EQ!+I7$S:@!|e4:A!s95B!|x&:B!{n%CQ!%RN2K!|]/!si$!|},!#?g-!t?$!|x-x!#T/&!$Tr$:DO4S:E!|p0!{b%!xM&WQ!#DsOxO2O2S:F!#Dq,!#DH&!#Cn$O4S:G!|_9EQ!|M,S:HO2S:I!|PG:CO2S:J!|P2:9O2Q:J!|P3:C!|PBE!|P+K!|P/!s^$:K!|P`!#4H2v!zB$S:L!#<l,S:MQ9VQ!|F/S:N!wW-rQ!#<M1:<Q6HQ!#;O&!#:`$!|s+I!|sI8`!|s-D!|s%OQ:FQ!|n&O!|n38`O!$[N%2Q:FQ65!si$z!sc$!#U=%!x|&!|p1!xi&!xG:!|p4!#:u-!%\H?!s%9EQ!&,o,:P!|v3!s$,S:Q!s95R!};'R!|9%Sg02=I!%\?5!sc$!&,B,EQ1b!si%T!sE$PO1S:UQ4YQ:TQ:U!st%VO2S:W!}/&!v6'6?!{W:S:X!{Z1SO2S:Y!{Z3IO2Q:Y!{Z4S!{ZBW!{Z+Z!{Z0SO1Q:Z!s^$!$M,6!zVA!#3/=W!#oX$:[!#C{/!{%1S:\!{+&!%DR$!{'=9!#C&%:IQ5OQ:T!s2$VO3O3Q6?g02>5Q:HQ6>!wD$V!#mb%6>O2O5O4Q!%W5$9OQ:X!#`S-fC!#bn$!#[i~!#[i,Yf!%0X-`!#[i~!#[iRdp!#[n4!$GM6Z!#[i+WQ9vO!$29&CO2S:]O2S:^fC!%CV:!#5L$!ya&mQ!%aV+!#>z,!y#+!|5&!y$7!$pu$;Q!$$J28mQ8nQ!$#R2o!#~81Q8r!#}A&t!s+$uQ8xO3Q8yO3Q!#}&8!#r@&|!#r--S:_!#r1`!#r'$!#F2%2S:`!#|G8!skA|!$nz+:`!#z^%:3O2!#|1'!#qXB!s+$!#zR'MQ1Bf1Q7i!$@p'1Q1^f!#BE%3!#yqF\Q1lO3O2Q8qfAO3!t:$!$z-H!#yX%iQ:4!#pT':]Q!%Mn~!%Mn0ZfE!}W-a!}W~!}WTep!}\5_p!}\6!}W,X!w`3!#nU$BfEfD!%&g$S:a!}x+DO2S:bO2S:cfD!%NPF8eQ5L!#7~$!#TJ+!#8W/f0!#Y</q!#9&29n!#a[%!sY-E!sY%!~v&!$O=0!#X?&!sQ%p!$:w$O2S:d!#YH%!#Yw'p!#Wz+!#YED!#[i%:e!t+%!vs$O2S:f!uK8!$#I-!#[i59UQ5iQ8bO!$<,>!t,$g!$<,SX!#Bk%!#<=&!#EM=:g!$;}3!$b^4!sZ/:aO2S:h!#II'!#]#&!#E=&D!#76%C!#76%`!#763J!#{u%1^!}k$xO2S:i!#3['!zRD!%Be,3S:j!xG%k!{4-f0O2Q:b!#45$!t>$!%mj1WQ2GQ8wO1S:lO2S:m!#:J-!%,4%8!#:K%O1S:n!#FZ'nO2S:o!%,B':[Q!s4$!%+zI:mQ:[Q!%mD^!%lW$W!tx%!%lW'WO2Q:lQ1x!%,~Q8wQ1x!#A8%!uX$<OBQ:oQ:o!s;&:oO2O<Q!$/h293!$|8+EO2S:p!$|8-:pO!$|8+Y!$/x1Y!$/x4[!$|8L!$/x4!#<I,!$-3@hQ71Q!%dq$!%'G+!#;T&7gO3O3Q:`!$8^+!#;QQQ7i!y[%f0Q8~O2f1O!%c\'!#;F'!yn+KO2!#i_$_!$|HT!%c>1W!%'S5V!#hs&!|91q!#Z%%:o!%'[,!{\'!|{$!sI$2S:r!{w/:iO2Q:]O2O3eQ9vf;!$7I':rQ:^!#<o+kQ!#<o~!#<o0[fF!#<o,b!#<o~!#<oRfp!#<t4!$S1+!#<t,f0fE!#<-GdQ5!$s^%8!$d#9!#=0$E!#7n0:!%~%3:d!#<64F!#<6/!$g=0!#;0&!#<6+!$MJ%n!#<b/p!#:h+!$fNDL!tQ-!v4$O!$fK?f!#<,1!#>Z&9pQ6HQ9U!#<,?_O2S:s!#<,SY!#<,2}!sT;Q:s!#<,48!t0@!#:t0XQ1V!$sR1!#?v+!#<?$E!#<?%D!#<?%a!#<?5!%ck$!#D%6!$ZH1!#Ni7p!$ZR+:jfDfEp!%dV>!%dQ<p+01IQ:hp!%+`/!%+K6ffCf~f}f>OYQ:cf0O!#6i$KQ:L!s3-9Bg02?GfC!#O#R!%=A<!$K|:!$Il87o!#MkDKQ!%aP,S:t!#NM':t!%6GGsQ1WQ7pQ1pf1!%ac%!#MS-f0fJfC!#8uG!#8o&2O6O4OB!s$%!s:$L!s+$!$@#A!%W$:!s+$NOBi2U3ZL!%>U$Ui2V3ZL!sH%Vi2W3RD!s3%Wi2X3BR!s3%X!%WVmK!%WV77SO2S:u!%WQ&!&M}~!&M}~!&M}=7S!#N?$!#Y9'!%Ws1:uO3S:wO2O2Q:w!&}V0FQ5n!t:1!}>2OQ5dp!%6k2!%nu'5pQ5_fy!%6L+!tS%!#4v,7S!tF$5jQ2JQ5qQ2M!%oM&OOftQ42!&H#8!%YDAi2Y2d!sD%Yi2Z2b!s2%Z!$E+$i2[1l!$@O$[!zl%2112J12[fgfEfAf5f1O5Q5I!z5hC!'+c7~O2S:x!z4'J!z4~!z4T!#7@6!#737!z4,A!z43@f~!$xB%!z08xO3S:!'92$:yOMf0O7f0i2\2HP!wo$\i2]3ms'!s3$]O:i2^3_H!#:J$^!xi%!x9%n2011000010121!$J=,!#4A$2!sLCi2_4DPOS!s4$_!sTE`3_H6!s3$`!sS'1!tO?3!tuH4!tGEa3_H5!s3$a!sSEb3_H!{p%b!sSEc3_H!|K%c!sSEd3_H!|~%d!sSEe3_H!}/%e!vKCi2f3_H!s3%f!t$Eg2_H!s2$g!sR?2!sR$h4ROOM!sT$hi2i3FR!s3%i!s+$5i2j2H!#<=$ji2k2H!wY%ki2l2fc!s2$li2m1F!s1$mi2n2t!xp%ni2o2t!w[%oi2p2t!w:%pi2q2t!vq%qi2r3s4v!s3$ri2s2a!{+%si2t2a!so%ti2u2a!so%ui2v2a!so%vi2w2a!so%wi2x2a!wA%xi2y2a!vx%yi2z2a!v7%zi2{2t!sJ%{i2|2t!sJ%|i2}2t!sJ%}i2~2r!&:u$~i302d!|s$3!sD%;i312dp!s8$1i324file!s4$!s|%8i334rsa!uF$33i342t!sT%4i352g!s2%5i363sp!sy$36i372lo!s2$!uq%=i381s!s7$8i393m!xF%39i3:4s0st!s4$:i3;1!wF$3;i3<1k!s1$<g02@Z!#6%?!#7,6!#6?~!#6?0Q1SOFei3=4GZPC!u&$=o").
Qed.

(** Case 9 from 0x16d84: gzsetparams(file, level, strategy); a negative result ends the call. *)
Lemma c9_tail : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre rest : list Z) lv st
    (ra t0 t1 t2 a0 a3 a4 a5 a6 a7 s4v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  gzsetparams_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) -> frm0 fc ->
  croom k r -> 0 <= lv < 256 -> 0 <= st < 256 ->
  implM psegs (gbind gops (gzsetparams gops gfuel r lv st)
                 (fun x => match x with (f, r0) => gret gops (f, r0 <? 0) end))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest)
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0 (wz lv) (wz st) a3 a4 a5 a6 a7
             (wz (dp + zlen pre)) (wz dp) s4v (wz 26) s11v (wz (zlen rest)) (wz (Z.of_nat k))
             (wz 79) (wz (bv_unsigned sp0 + -144)) (wz 67464) t3 t4 t5 t6)
        F (wz 0x16e54) fc None m (seg_rom psegs)).
Proof.
  intros until fc. intros GZSP HW FRM ROOM HLV HST.
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzsetparams HW) as (ENV & GZF & STKB & AL).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply igb; [eapply (GZSP r file lv st ltac:(unfold in_int; lia) ltac:(unfold in_int; lia) (room_0 _ _ ROOM)
                         (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW));
               [ exact ENV
               | split; [split; [exact GZF | reflexivity] |];
                 split; [rewrite gzw_small by lia; reflexivity |];
                 split; [rewrite gzw_small by lia; reflexivity | exact (env_wr_okf _ _ _ _ _ _ _ _ ENV)]
               | exact STKB | exact AL | exact FRM ] |].
  intros [r' rr] s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & (RES' & RNG' & STEP' & API')).
  subst ms'. cbn [fst snd] in ENV', RES', RNG', STEP', API'.
  pose proof (gzf_after _ _ _ _ _ _ (r', rr) _ _ GZF RES' STEP') as GZF'. cbn [fst] in GZF'.
  destruct RES' as [A0 _]. subst a0'.
  pose proof (mode_after _ _ _ _ _ _ _ _ GZF GZF' STEP' (hw_mode _ _ _ _ _ _ _ _ _ _ _ _ _ HW)) as MOK'.
  pose proof (hroom_after _ _ _ _ _ _ _ _ _ GZF GZF' STEP' ltac:(split; apply Z.leb_le; vm_compute; reflexivity) ROOM)
    as HR'.
  pose proof (gzw_sign rr RNG') as SG.
  replace (ret_pc (wz 93788)) with (wz 93788) by (apply bv_eq; vm_compute; reflexivity).
  cbv beta iota. rewrite GRET. apply implM_ret.
  step. if_cases K; zify_cond K; cbn [snd] in K.
  - (* r < 0: goto exit *)
    replace (rr <? 0) with true by (symmetry; apply Z.ltb_lt; apply (proj2 SG); exact K).
    step. apply evt_done.
    eapply join_stop; [exact HW | exact FRAME' | exact ENV' | exact GZF' | exact MOK' | exact API' | exact FRM'
                      | exact HR'].
  - (* r >= 0: the join *)
    replace (rr <? 0) with false by (symmetry; apply Z.ltb_ge; apply (proj1 SG); exact K).
    step. apply evt_done.
    eapply join_gen; [exact HW | exact FRAME' | exact ENV' | exact GZF' | exact MOK' | exact API' | exact FRM'
                     | exact HR'].
Qed.

(** Case 9, gzsetparams(file, level, strategy): two operand bytes, 1 and 2 by default. *)
Lemma case9 :
  gzsetparams_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 9.
Proof.
  ltac2:(KReplay.run1z (kr_t_HarnessCase ()) [] "#1L9p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p'2p'3g02FOg001IS10p,2Stp,3ptrp,2DSp,2ISp,2Clp,4gopsp,5gfuelg002Vp,8stack_ofp,4addrp,3zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&7dblocksp,7i!s0'3envp,5framep,5wr_okOFg003jS11!t[&2Stg004IS12g004lS13g005JS14Q!s%1g005oS15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g006TS1=Q12Q13Q!sP%>O1S1?O1S1@pB1000S1A!tP$Q1Ag0076S1BQ1<!s%%g007TS1CQ1<O1Q1=g0084!vp3O3O1S1DQ1B!s%'CQ1BO1!sl+!s%Mg009BQ!ut$9nS1E!uk$!uc&FO1S1GQ1<O2!uG'!ug$HO1S1Ig00:SS1JfRg00:mS1Kg00;LS1LO1O2g00;kS1MQ1Bg00<ES1NfEg00<eS1O!t3$E!s+'!t<&PO1S1Q!s2%RO2Q1O!sD$!w8$SO1S1TO3g00=CS1U!y~@!y_%8GZ_STACK!yju6clientfSfRfQfNfMfKfJfPfOfIfHfGg00>WS1VQ1BfFfEO3S1WOOg00?7f3O1g00@@!u23fVfKO5f2Q!uR~!uRPVfUfTfQfP!uV$SfRfLfKfJQ!uM%IfHO3S1X!uM$ASS1Y!sn%fWfVfUg00AnS1Zg00BNS1[!uC%Q1BO2O1S1\fQfOfRO7Q1Y!tG'!s_$TfUfSfQQ1ZQ1[!{@%!sX%]!sR&!t1&TfSg00BnS1^!vF5!uY5fMO6g00D@S1_Q1;g00DfS1`g00ECS1aQ1;fQO2S1bg00EmS1c!~`2Q!{o%dO1S1eO1!s$%S1fO2O2S1g!uB+g00FKS1hQ!#5^;!#5:ifTfSfLfMOB!tD%G[S1i!yh4MO4!sE%HoS1j!sE=JBS1kfSfQfNO3!s9%KVS1lQ10fSfKg00LdS1m!xh&JfIO3S1nO1!sf'N3S1o!#46&!s7$TS1pg00O0S1qf0O2S1rg00ONS1sf0Q!~]&4Q1:!vg%tO1S1u!vl%vi201xpB0120S1wQ1n!tb$!zV,WfTQ1g!te$OjS1x!tD$nO2S1yO5Q1YQ1sQ1qfKO2!s3$pQ1`fKQ1yO2fR!s:&sQ1yg00Q6S1z!t\'!#42%{!#3|&!s%+!s?&|!s,%}O1S1~O2S20!t/-Q1`fR!}L-!#4k%4!s%=tO1S21O1S22!yg'!ym&23O1S24O2Q1b!t1&M!uZ$NQ1b!s}$8O1S25O2Q1qO3!tO$bQ1zQ!u23FO1S26O1S27O1S28O1O2S29O2!s$?g00QSS2:!#:=%0!}>$Dg00RaS2;O2S2<g00SAS2=g00TUS2>!sQ$O1!{S6!#>-$4h!#>5,fNg00U_S2?g00V<S2@!#:Y&g00WNS2AQ1TfJO2S2BO3O9fUg00XfS2C!#5l~!#5lLYfXfWfV!#8H%PfOg00Z;S2DQ1`fLQ!zM&!|7$KfJO3S2EO2S2FO2!sB%g00ZXS2GQ!uo,Q2BO3S2HO2O2Q2HOMg00[5S2Ig00\@S2JfIQ1_Q1;!z#$aQ1;fRO2S2KQ!#40$!tV$HfGfFfR!sO%fMO2fEfDfCfBfAf@f?f>!si+fL!y=$5O1!t?$!sW%LO2f=!sI'!t+$L!s4&!u1%!s?%x!~^$O2S2M!s;'g00]KS2NfYO1!sO,!zE/SO1S2O!{E&2S2P!uC,2KQ!#6j2!sT$Q!{s,R!ts,!|a1E!s21!s%+9!|]1!s$-2S2Sf<f;f:f9OOf8!u7,kQ1T!sG%Tf7g00_;S2UQ1<O1S2VfTg00_]S2WQ10O1O7O7f0!#:$%!x|$Q1\fSfQfT!#:n0ZfYfWfXfVfTQ!#:^0ZfWfVQ!#:YIPO6!xl3TO2S2X!xl&S2YfRfU!t-$Q!#9q~!#9q&WfVfOfPOB!t?$!#9l4PO4!s@$j!s@<kfVfTfQO3!s4$lQ10fVfNQ!#9X'MfLO3S2Z!#9X%Q!#9S%wQ2Z!#8Z1ZfWQ2YfN!}-&2ZO2S2[!#8U-N!#8U-NQ2[O2fU!#8U'2[Q!#7n3U!#7n024O2Q2X!#7012XQ!#7$/2XQ!#6XB!y2/[fZfX!y6$U!y22[!yh%!y2IQ!y25UO2S2\!y2+]fSfV!y2~!y22XfWfPfQ!y2<Q!y2<!s@'kfWfUfR!y2/WfO!y2,NfMO3S2^!y25^!y22[fXQ2]fO!y2'^O2S2_!y2/O!y2/OQ2_O2fV!y2,_!y25V!y27\!y23\!y22\!y2BQ!#<],2<Q2=Q!#<CRRQ2?!#9H/AQ1TfNO2S2`O3O9fYQ!#</~!#</N]f\!{e$W!#K#%SQ!#<&$P!#<&/OfNO3S2aO2S2bO!#<&%Q!#;}1`O3S2c!v`%cOMQ2IQ2JfM!{y3VO2S2d!#;s&UfT!#L7$fV!#;B%QO2!#Nu$fF!#;{&!#;s+P!#;s5PO2S2efAQ!#;k+bO!#;k0!wA$f!s;+2Nf]O1O2Q!#;D/dQ!#:}%2S!#=:$f=OOf<Q2Tf;Q2VfXQ!#9j1!#3D%]f\fZf[fYfW!#3D1^f[fZ!#3DJT!#3D4XO2S2g!#3D'hfVfY!#3D~!#3D0[fZfSfT!#3D;T!#3D;!s@'kfZfXfU!#3D-ZfR!#3D+QfPO3S2i!#3D4i!#3D1^f[Q2hfR!z8'iO2S2j!#3D-R!#3D-RQ2jO2fY!#3D+j!#3D4Y!#3D6g!#3D2g!#3D1g!#3DB!xl+_f\f[!xlKU!xl5YO2S2k!xl+lfWfZ!xl~!xl2\f[fTfU!xl<U!xl<!s@'k!{z$V!xl/[fS!xl,RfQO3S2m!xl5m!xl2_f\Q2lfS!xl'mO2S2n!xl/S!xl/SQ2nO2fZ!xl,n!xl5Z!xl7k!xl3k!xl2k!xl@!#90dV!#907RO2S2oO3O9f]!#90~!#90Oaf`f_!#59$!#HG%!#90$T!#90/SfRO3S2pO2S2q!#90:oO3S2r!v`%r!#90'Q!{w3ZO2S2s!#90&YfXfPfOfNfZ!#8W%UO2S2tfM!#9G%!#9;%!#93+T!#935TO2S2ufE!#93,q!#931R!}6%v!#93+a!#934s!#93,!#OO%OOf@Q2Tf?Q2Vf\Q!#Kw6af^f]!#3%JW!#3%4[O2!v,,\!~{~!~{2_f^fWfX!~{<X!~{<!s@'kf^f\fY!~{/^fV!~{,UfTO3S2w!~{5w!~{2bf_!v53\O2S2x!v8'V!z3'wO2S2!#]+/V!#3=-VQ2yO2f]!#3=+y!#3=4]!#3=6x!#3=2x!#3=1x!#3=@!w|~!w|/`f_fXfY!w|<Y!w|<!s@'kf_f]fZ!w|/_fW!w|,VfUO3S2z!w|5z!w|2cf`!w|3]O2S2{!w|'W!w|'zO2S2|!w|/W!w|/WQ2|O2f^!w|,|!w|5^!w|7{!w|3{!w|2{!w|>!#89dZ!#897VO2S2}O3O9fa!#89~!#89Oefdfcfb!~U$]f\f[!#89%X!#89/WfVO3S2~O2S30!#89:}O3S3!#7#$31!#89'U!xz3^O2S3!#52']f\fTfSfRf^!#7]%Y!#_N%OfN!#8>&!#86+X!#865XO2fI!#83+!to%!#83,VO2S33O!#J@,e!#83332!#83,!#Kg%OOfDQ2TfCQ2Vf`!#830!~3~!~3,bfafZf[!~3<\!~3<!s@'kfbf`f]!~3/bfZ!~3,YfXO3S34!~3434!~32ffc!x73`O2S35!x7'Z!y'&34O2S36!~3/Z!~3/ZQ36O2fa!~3+36!~35a!~3635!~3235!~3135!~3?!va9]!va<!s@'kfcfaf^!va/cf[!va,ZfYO3S37!va57!va2gfd!va3aO2S38!va'[!va'7O2S39!va/[!va/[Q39O2fb!va,9!va5b!va78!va38!va28!va<!#5ld^!#5l7ZO2S3:O3O9fe!#5l~!#5lOifhfgfffc!}:$`f_!#5l%\!#5l/[fZO3O2S3;!#5i93:O3S3<!v]$3<!#5i'Y!xu3bO2S3=!xu'af`!#oa%b!#58%]!#YD%!#oq'fN!#5i+\!#5i5\O2fM!#5i,;!#5i1Z!sR,Q2Nfi!#5f4=!#5f,!#HB%OOfHQ2TfGQ2Vfd!#5f2!|j5_!|j<`!|j+ffdfa!|j/ff^!|j,]f\O3S3>!|j5>!|j2jfg!vs3dO2S3?!vs'^!|j'>O2S3@!|j/^!|j/^Q3@O2fe!|j,@!|j5e!|j7?!|j3?!|j2?!|j=!vE9a!vE+gfefb!vE/gf_!vE,^f]O3S3A!vE5A!vE2kfh!vE3eO2S3B!vE'_!vE'AO2S3C!vE/_!vE/_Q3CO2ff!vE,C!vE5f!vE7B!vE3B!vE2B!vE:!#4/db!#4/7^O2S3DO3O9fi!#4/~!#4/Omflfkfjfgff!#C%$!#4/%`!#4//_f^!#4/$E!#4/:DO3S3F!v]$3F!#4/']!xs3fO2S3G!xs'efd!#ga%f!#3V%a!#TC%!#gq'!#{F&!tb&!#4/3`O2fQ!#4/,E!#4/1^O!#4//m!#4/4G!#4/,!#D;%OOfLQ2TfKQ2Vfh!#4/2!|N5c!|N+jfhfe!|N/jfb!|N,af`O3S3H!|N5H!|N2nfk!vY3hO2S3I!vY'b!|N'HO2S3J!|N/b!|N/bQ3JO2fi!|N,J!|N5i!|N7I!|N3I!|N2I!|N;!v%%kfiff!v%/kfc!v%,bfaO3S3K!v%5K!v%2ofl!v%3iO2S3L!v%'c!v%'KO2S3M!v%/c!v%/cQ3MO2fj!v%,M!v%5j!v%7L!v%3L!v%2L!v%8!#3Odf!#3O7bO2S3NO3O9fm!#3O~!#3OOqfpfofnfkfj!#@d$!#3O%d!#3O/cfb!#3O$O!#3O:NO3S3P!v]$3P!#3O'a!xq3jO2S3Q!xq'ifh!#b$%j!~v&e!#OY%!#b8'!#rz&!tb&!#3O3dO2fU!#3O,O!#3O1bO!#3O/q!#3O4Q!#3O,!#Ay%OOfPQ2TfOQ2Vfl!#3O2kfmfkfh!|2/nff!|2,efdO3S3R!|25R!|22rfo!v?3lO2S3S!v?'f!|2'RO2S3T!|2/f!|2/fQ3TO2fm!|2,T!|25m!|27S!|23S!|22S!|29!uq+ofg!uq,ffeO3S3U!uq5U!uq2sfp!uq3mO2S3V!uq'g!uq'UO2S3W!uq/g!uq/gQ3WO2fn!uq,W!uq5n!uq7V!uq3V!uq2V!uq6!~{ej!~{8fO2S3X!~{$q!~{~!~{Quftfsfrfofn!#?X$!~{&h!~{0gff!~{%Y!~{;XO3S3!#Jr$3Z!~{+e!xo3nO2S3[!xo'mfl!#\j%n!~J&i!#Lk%!#\z'!#lm&!tb&!~{4hO2fY!~{-Y!~{2fO!~{0u!~{5[!~{-!#@m%OOfTQ2TfSQ2Vfp!~{3!{z$qfi!{z,hfgO3!{w4!sB%ifhO3S3\!|'2vfs!v:3pO2S3]!v:'j!|''\O2S3^!|'/j!|'/jQ3^O2fq!|',^!|'5q!|'7]!|'3]!|'2]!|'7!uX5jfiO3S3_!uX2wft!uX3qO2S3`!uX'k!uX'_O2S3a!uX/k!uX/kQ3aO2fr!uX,a!uX5r!uX7`!uX3`!uX2`!uX4!~[en!~[8jO2S3b!~[$u!~[~!~[Qyfxfwfv!~_$qfpfo!~[&l!~[0kfj!~[%c!~[;bO3S3d!v]$3d!~[+i!xm3rO2S3e!xm'qfp!#YY%r!~&&m!#K?%!#Yi'!#g7&!tb&!~[4lO2f]!~[-c!~[2jO!~[0y!~[5e!~[-!#?y%OOfXQ2TfWQ2Vft!~[3!{a1lfkO3!{^2zfw!uo3tO2S3f!uo'n!v|0mfl!v|%g!{g/n!{g/nQ3gO2fu!{g,g!{g5u!{g7f!{g3f!{g2f!{g5!uB/{fx!uB3uO2S3h!uB'o!uB0nfm!uB%i!uB/o!uB/oQ3iO2fv!uB,i!uB5v!uB7h!uB3h!uB2h!uB2!~%er!~%8nO2S3j!~%$y!~%~!~%Q}f|f{fz!~,$uftfs!~%&p!wg0ofn!wg%k!~%;jO3S3l!v]$3l!~%+m!xt3vO2S3m!xt'uft!#WS%!$%}%fq!#Iq%!#Wc'!#cO&!tb&!~%4pO2fa!~%-k!~%2nO!~%0}!~%5m!~%-!#?#%OOf\Q2Tf[Q2Vfx!$'&2!vY,z!uU3wO!#tL'q!v_0pfoO3O2!{E/r!{E/r!sT0qfp!w5%nO2fy!{Y,!$3w5y!{Y6!tZ%xO2S3o!{c3o!{c2o!{c3!tn+s!tn/s!tn0rfq!tn%pO2fz!tn,p!tn5z!tn<yO2S3q!tn3q!tn2q!tn0!}Qev!}Q8rO2S3r!}Q$}!}Q~!}QPp+01Bp+01Ap+01@f~!}^$yfxfw!}Z&t!w[0sfr!w[%!x#$!}Z7rO3S3t!}Z%t!}Z+q!{'3zO2S3u!{-'yfx!#U^%!{T&fu!#HP%!#Un'!#`z&!tb&!}Z4tO2fe!}Z-sO!}Z1r!}Z0!un$!}]5u!}]-!#>%%OOf`Q2Tf_Q2Vf|!#<`2!{'$u!{'/v!vN0uft!vN%vO2f}!{',v!{'5}!{'<|O2S3w!{'3w!{'2w!{'1!t_+w!t_0vfu!t_%xO2f~!t_,x!t_5~!t_<}O2S3y!t_3y!t_2y!t_-!|bez!|b8vO2S3zO3O9!x@$!|e~!|eTFp+01Ep+01Dp+01C!|o'}f|f{!|k&x!wb0wfv!wb%{!|k;zO3S3|!|k%|!|k+u!|k3~O2S3}!|k'}f|!#SN%~!|:&y!#F`%!#S^'!#^>&!tb&!|k4xO2fi!|k-{!|k2v!|k4F!|k5}!|k-!#<k%OOfdQ2TfcQ2Vp+01A!|n3!{$$y!vD0xfwO3O2O2!sW$!{$+!sI/yfxO3O2!{94!#5D$!{<:!su&S3~!{?3~!{?2~!{?/!tL5zfy!tL<C!tL?BO2S40!tL240!tL140!tL+!|ce~!|c8zO2S41!|c'F!|c~!|cTJp+01Ip+01Hp+01G!|m1!#:h,!|o&|!w`0{fz!|o$42!|o:41O3S4!yt$Q43!|o+y!|o2!t?$O2S44!|r&!tK,!#Qk$!sG$!|J&}!#EZ%!#Q~'!#\>&!tn&!|{4|O2fm!|{,42!|{2z!|{4J!|{444!|{-!#<4%OOfhQ2Tfg!|{&E!#:k5!vK-|f{!{,<F!{,?EO2S45!{,3!$4{14!$4{+g00a2!{/a!wF$!{28}O2S46O3O9S47p+01I!{5~!{5TMp+01Lp+01Kp!{D'!{:$!#932!{5%p!{@$!wk/~f}!{8%8!{8;6O3S4!w0$Q49OMS4:!#3=1!v5'4:O6!{V&|!{V6FO2S4;!{V-!tl%!#D^$!sG$!s[%p!#6E$!#Z[%!{_+!sx+!u:&!{\3!s=$O2fp!{_-8!{_2}!{_4M!{_5;!{_-!#:~%OO!#{]+!$xG7E!$xJ,!s5'26O1S4<O1S4=!$xI+S4>O1S4?!s2%@!s=,AO2S4Bfj!|j&H!|j,!wQ%!%6K~!%6KNp!z45!#6H+!z/,!#6f+!#6W,!z2%!wp$f0O3OO!#h=$!sV+B!#hC'!sU$f1!#hF&!#]-/!sP$f2!#]1$p!y$&D!{</!tE$f3!#=|+KO2!#4L1!sZ$f4!#4O'g00bDS4C!{:$:!#3SdH!#3S75O2S4D!#;_&O!#3P~!#3PRSp+01Rp+01Qp+01Pp!#3d9I!#3P+F!vo3Ef5!#3S$!$0}:4DO3S4!$0}$4FOM!#37&p!#;5+!#3:/LO2S4!$1,&S4H!tY1!#=D,!sS$!~g,GO2S4I!#GR&!#QG'!#3I-F!#3I-S4J!sc,FO2S4Kfv!#3O,!$1T25!#3O3SO1O2S4L!#3R0!$1Z&S4MQ2S!#4{&OOfqQ4Bfp!~J&N!#<6,3i214DLENpB1121i223DLO!s3$2i234DRNG!s4$3i244DATA!s4$4i252HW!s2$5f}!#33~!#33R!#:<;!#BU+!#Bn+!#B_-!#:?%Q1Z!yS$!#360!sY$A!#36/@!sP-!#3<8A!sH-!#3B,C!{-3B!sN-!#3H%J!#3H7C!sO/!#3N&cNS4N!#3N3g00ddS4O!#3SC!%:E$Q!#IC$P!s`$2GlS4Q!#45E!#4-+G!{E'Q1{O9Q4P!s}+!sm'Q2<O2f0g00g@!tcE!u7$hKS4RQ1DQ2;f1g02DXf0Q1qO2O4O7i262x0i271fi281rn2001126000120127128!%AB%4S!#5W$N!#5W~!#5WR!#5R1Op!#5R5p!#8$$!#5W&E!#9H3!x~/S4TO2S4U!sK'!s@&2S4VO2!s5+MO6!#5W%B!#5W5KO2S4W!#5W'X!tY1!#_Z&!sP$Q4K!#5E0!#h}&!t{,!#5G-Y!#5G+EO2S4Zfu!#5G,!u0$[!s4'VO2S4\!#5F/R!u@%]!#5F0W!#5F'^Q2S!#CA&OOS4_fpQ4Bfo!#5I%M!#5I&g00iKS4`Q1H!tn$E!%;U64!#BR6!%;s-4!sM4!s%%PO1S4a!#B\-b!s3/cO1!s$AS4dg00inS4eQ1HQ4dO2O3S4fg00jaS4gg00kMQ4`Q!|~%27O1S4hQ4e!s7&!t0$2O3!sI'q!sA-b!sA-3Q1QO1S4i!#E60!uM$4aO1S4j!tc/kQ4eQ4iQ4k!t^%lO4S4m!sb$6O1S4nQ2Ig00l?S4oQ1<Q!s+@g00ll!%>`$4pg00mYS4qQ1<fqO2Q4pO4Q!s5%xO2S4r!s8/~O2S4s!sr'p!s<%Q4\!s^&S4t!sQ'!zu$O2S4u!tN1!sZ+Z!t:1|O2S4v!sL32S!t$+wO4!t&/BO2S4x!uX7!sb&fv!sa+y!tB'!|j$z!t34P!sP+{!t1/AO2S4|!u592L!sZ+}!t>&zO2S4~!tT3s!sN'50O4!u9$2V!wd=!s\'w!s\+1!t^,KO2S52!vg4]!sR&!u1/IO2S53!t&9u!t&+!wB'{O2S55!sN3t!sN+6!t',Q4XO2!u0>Q4Y!xF1}O2S57!sL4^!u'6@O2S58!s}:[!s}1yO2S59!u%3r!u%+:!w3%O4fpQ2;!{Z%n;S5;Q1;Q!#5/'1qO2S5<O3S5!%J^'O!#3t3!#4C1EQ4=O1S5>!}T+5?!s/'!#OD+5AO2S5B!s|4EQ!#Oi,5CO2S5Dn010!s#$20000S5E!#634O7g00nhS5FQ1=Q1IO1S5G!ul$IQ4fO2S5HO2Q1MQ5Gg00oBS5IQ10Q4BO2Q5HO3dS5JQ5FQ2;g00hkS5!yc$LQ1M!s9$10DS5MQ4fO1Q5K!sU$NQ!t:&[g011DS5O!#@/$5PO1S5QQ4qQ5PQ4RQ!s?$Q4mQ4nO4O2S5R!tX&Qg0120S5S!s~&R!s~$Tg012aS5U!w[$144S5Vg015<S5WQ2I!|&=!s+$5:Q59!xw%58Q4tO4Q52!yI4z!sH&7Q!#3=2!w7$X!sy1!|q&Q4IO2Q!~a%!#3_'}Q55Q!{g%!}qE!#6%$S5Y!t>,LO2S5Z!{44L!{e-!#5w'yQ4vQ54!|{/H!|{BJ!{|+!#7;4M!t2-!#4t9!#LO,!#O9,!#G10!t0+~Q!#4q&O4fqf0!#L;72i291ypB0129!}/%Q!}&'g016CS5[O3g016hS5\!s>$Bg017MS5]Q4i!s7$lO3O3S5^Q!sG'!#?z&nO2S5_O3S5`!|@-101Q5Eg0188S5aQ5=Q4AQ5AQ5CQ4nQ4iQ4l!{0$BQ!}I%b!s4'!xy$cO9O4Q5=Q2;!|,%f0O2S5d!|#%Q5=f0O3S5e!s3$eQ!#V+6!#IWF4P!sP$!#IGPK!#IG1!#Gi%R!#Gi~!#GiR!xo$Up+01Tp!#VQ&!#Gs+!#_W$!{n$!#Gi+I!z/3H!#Gi/5fO2Q!#GV2S5g!~zF4Q4v!~X&XQ!#?q0NO2S5h!{l>p!#;|&iO2S5j!{Z&|!#3G3FO2S5k!}K:~!~_&l!t$3JO2S5mO2S5nQ!#?K0EO2S5o!sj'}Q4sQ51!|s%S5p!#3xA55!t?&q!sw,OO2S5r!~H9!#I?$VO1O2S5!#@$&O4S5t!sf,MO2S5!#C;3!#6s%S5vQ58Q5Y!#4S,!#L14!tQ$w!#L1&5xO2S5y!vQ:!si0!y5&!#K{,5z!#4-'x!s\;Q5w!#KK&5{!#?>5DO2S5!#5X?5f!#5>+57Q4y!v4%}!s,%~ft!#4y$f1Q5BQ!#=F360fs!#5a%Q!#Zv0:1KpB112:f1!#3W'g019OS61O3g019oS62!#;O$:MS63Q5[g01;aS64Q13!#J#$65Q4`Q65Q1{Q4e!s/%O2O3S66O2S67O2!u?$MQ1<f0!v3'{O2S68O3i2;1bpB012;S69Q!t;$!wx-qQ67!uq$69Q5FQ1<Q6!#j`,!xA&Q5<O2S6:!sR&g01<IS6;!sd+6g01=dS6<g01>LS6=Q5[Q5]!tx$;Q66O3S6>O3S6?g01?8S6@Q5[Q65!sA$O6S6A!u4%Q6?Q68Q1<eO3S6BQ!#YI$5gQ!wH$5B!w+5Q!#PT8!#PN4EQ!%nh+S6CO1!s$1S6DQ!#OV$6D!vy%Eg01@NS6FQ6=!#OT+!wV%G!#O9+!sq$!#OT81:O1S6H!sD$66O4S6IQ4n!#4t+!~;55tQ!}/+5v!z_&68O2S6J!}%'5yQ!zU%!$P[+!#E1,!#EV+O2S6K!zU7Q5FQ!#Dh'6EO2S6LO2S6M!#Dk$Q!#Df$5BO2Q6LO3dQ!#DS&Q5MQ6E!#DN'6N!sp$!#D63!u\$O4O2S6O!#D6&Q5S!sa%6O!sa$Pg01A:S6Q!zK$<Q5VQ!#D&F4y!}S$!}[$|Q4tO4S6RQ!#5B+!~8'5n!#4Z$6SQ4x!#7g3GO2S6T!w?1q!#7V2KO2S6UO2S6V!#7V$!#8A+}!#5W+S6WO4S6X!#DFB!#:3$S6!#DF,PO2S6!#DF3!#7L-W!x3%[!#7L+6\Q!#:a'!#9Y&f0O2S6]Q5v!#78?!t=$^!#78&6_O2S6`!t|:!#783J!#78+S6aO2S6b!#6''X!s_;Q6^!#7;&6c!#7;+!#;1+!s]8!#>W0I!#>W+S6dO2S6e!#Ef,!#;o&S6f!{w$uQ6Kft!{X&R!#Ej0<1tpB012!#3j%f0O5!#5b%63Q5[Q64Q!#6e+!#BS%!#6j%!#:''3S6gO2S6h!#6o7!v@,iO3!#6o&j!#6o6h!#6o$j!#6o&i!#6o-6:!sG+;!sT+6Q6<Q!#6U2gO3S6kO3S6lQ!#6P+gO3O6!#6M&lQ6i!#6M$Q!#hm5!#F7|L!#F78S!#F7~!#F7RWp!#F<4!#g11!#F<$!#F7+JQ6eO2S6m!#dM$6n!#Ex/6!{@'!~n5!}o26J!}e'6`Q6fO4S6p!z~<!#;%B!#WI,2!#:n,q!#;%4r!#;%&r!{3%sQ!#:|126O1S6t!#:|,q!#:|<9!sA&6gO4S6u!#:y/!ur0!#7H,6S!#:s&iO2S6v!#7B&6TQ6W!#Se$6pO4S6w!$?F+!&,_4EQ!#Yf&!uR,xO2S6y!~\7!#;60sO2S6z!#Xx&!#;3%6KO2Q6z!#;33s!#;3&!#;09u!#;0'{!#;0/sO1Q6{O3dQ!#;$R51Q4s!#8{%|Q5o!#;'%}Q!#8y+!#65&6V!sN&~Q6]!#;'3HO2S70!wO1Y!#;'2LO2S71O2S7!#XE%!#;]+}Q4|!zc&S73!#XHC!#=,%S7!tQ-QO2S7!#b32!#;$/XO!tK$6!#;$+77!yC,5q!|7$l!#:v?!t3$!%Cs&S79O2S7:!tr9!#:v4K!#K0/7;!#:s'|!s\;Q78!#:s&7<!u,-=Q!#Oy2!#:v?J!#:v,7>O2S7?O2S7@!tO+!#?G&O4S7AO4fvQ6yfu!{C&S!#:y-!#:t&lQ6if0O5!#87%6oQ!|S$!{z7!#3X3!#cl7!s%J!$4f$7O1S7BO1S7C!}F$7D!#4,2!}c-7E!s95F!#4J%7FO2O3S7Gg02=IS7H!#4%5!sf$!#pU,EQ1d!sl%I!sE$DO1S7JQ4eQ7IQ7J!sw%KO2S7L!#4T%!#3f7E!s+4!#3r$>!tv/M!s,%N!s8,OO2S7P!#4$6S7Q!#4'/7GO2S7R!#4'2yO2Q7R!#4'27G!#4'@!uB$O4O2S7S!#4'-!s^$7S!s^$UQ!#4$@!#3^-6~Q!#76+70Q!~S'!z=%f0!z<>9!#`7%6yQ5]Q7IQ1;Q7KO3O3Q7Pg02>5S7TQ6xQ7O!wX$K!#_g%!vY%UO5O4g01BMS7V!zy&7Qg01C\S7WQ!$CS%!#<n%2NQ1KQ1L!wA%XO2S7YQ2DQ7Y!sA$L!#3W$ZO3!s^&6aQ2DQ6a!#lW$7!#bY$DGS7\!s|$B!sM%O1Q1Bf0!$$8$!s9-Q1Bg01Dl!s9%f1f0O3S7]O1!um%!$$h%7^Q7YQ6ag01EJS7_!t$'!s%/`!t/0!s19`!sS&!v;$g01F0S7`!tT+FSS7aQ1`!tT$2O4O2i2=1m!sc$=i2>1n!s1$>S7bp!#~o&J!sr%p!$-J%7!%[/'g01G7S7cQ11!ts,2N!vb$!tk91!wz&2Nf0O1!xg&0S7d!wV'!#Cx'!sN%!#G5+7eO<OBS7fQ7ZQ7[Q!v?82D!v?E2D!v?/Q!v:'Q7aQ2D!v5,!v0%!v''g!wb%Q7f!y7'Q1qQ!upN7dQ1LQ1q!uN'!y^$hO<S7iOBO<g01G\S7jQ!w8%W!z]+2Q1p!#O/+!v-/kQ7\!tM'!{8%pg01HCS7l!si%!s\,!w:'!s6&O2!w447eO<fsO4S7mQ7kg01HeS7np!#<K$Q1pQ1q!#<[0og01IJS7pp!#;G$RO2S7q!sP%p!$A,&!s]$!sA%r!s4'!#G3%1RO2O2!&Zf$!&Zl%7sg01J;S7tQ1{Q1~O2S7u!$c,$!#\v$7v!sk'~O!$5i$qQ20!sl'S7w!s/'x!sN'!s\$yg01JcS7zg01K?S7{!t,%f1O3pB0000i2?2Ha!wo$?S7|Q7yQ7z!uk'0!tt-!sF$}f1Q5Fg01Kcg01LI!t7'O2Q7veS7~O1S80Q7w!w`$Zg01LjS81O1Q1CQ81!|D$MVS82!~j$O2S83g01N4S84Q1B!sE$NRS85g01O6S86!s;'OaS87g01P@S88Q88g01P`S89g01Q@S8:!~>%QkS8;!s1%RNS8<!tS$5O2S8=g01S1S8>Q!|f08?O3S8@g01STS8Ag01T;S8!{6$8@Q!sT&qO2S8CO3O4g01T^S8DO7g01U>Q!tn&Q89O2S8Eg01U`f0f2Q5FQ2;Q6!z'$!#xj%VRf0f2O2Q61O3dg01W!t+&f1O3O4S8Fi2@4__ffpB212@i2A8__varmap!s8$Ai2B5__wit!s5$Bi2C4__x!#6F$!$Kp$!#85%!&R~%!uY&GQ2DQ8G!$8~$3!x7$Cf0p+01QO1i2D7__arith!s|$Di2E6__sat9!s6$Ei2F!s6%8!s6$F!s<'G7!s<$10!s7$Gi2H4cstr!s4$Hi2I3HK!sA%IO4!#9v3g01W]S8HQ1BQ6dO2!tw%I!tw$IQ2NQ!sA%!$7`'O1S8JO2O3e!#:1&mQ6nO3S8KeQ8Kg01X=S8L!t3,KQ7?O2S8!sS$!#T^~!#T^,NQ!#T^7U!#T^~!#T^RYp+01Xp!#Th/!$KG6Of0!#TE+!#N0EYQ58!#L'$8NQ5k!#s=$!#K~+!#ID&7!#Hi$S8O!#A^,!$00174!#Mx2MO2S8PO!#Mu%!#NO+}Q4x!#LI%S8Q!$#?D!#Oz%8R!#Mu+RO2S8S!sJ-!#Mu3Y!#LG$!#Kk&8T!#Ct,YQ6JQ5q!#Mr?!t0$U!#Mr%O2S8V!tl:!#Mo3!&Sj/!#LC'o!sY;Q8U!#Ml%!t|-WQ!#e{1!#Mi@K!$$C9!#Q|&O4O4fwQ7Pfv!#FG%T!$bi-i2J1zpB012Jg02I@S8X!z-6!#{-1!$D,6!#{8,!te%7>!th'!|s-p!$XQ/!$__1!${]'!$ql$7@!$B|+fup+01Yf:fqfpQ!#?]'X!#?]6X!#?]/8Y!#?]4Q!#?X$X!sW-!#?X-X!#?X<tO4S8ZQ8YQ!#?S$Y!#?S1!z9$S8[Q!#?N$L!#?3$8\!#?N+LO2Q!#?C1N!#?C68]Q7uQ7xQ7|Q7}Q!#=7%ZQ!#=/1Z4S8^!#:p%!#<}'ZRS8_!#;0+7Q88!s%$9Q85!s=9:Q1BQ8Cg01[6S8`Q8?O4Q8DO7S8a!s[B?g01[]S8b!#<j&uO2S8c!sf&O7Q8EQ8!#9z$@!#;[$!#;R$!$i]&q!ws/dQ1s!yE,uO2O2f!#:2$D!#:d$!#:p-!#:e$!#:]$!#:V$Q!wb38[Q8\Q!vjGQ!ve2Q!v`YQ8`!u~'{O2S8e!vf+f!saBeQ8bQ!vVJ7y!vF${!vADS8g!vD5OZQ2DQ8MQ4VO2f0O6i2K1!sB%KO4OBOBi2L3sf!sp%LOB!s-%pB012:!#TX&=Q5KO3g01\DS8h!$2>~!$2>4J!#=M8Q!#=M~!#=MR!#616!#6#8!#k,'H!#8&2G!$2>/8iO!$2>4!#>#E6!$/T&Q4x!$>7%u!#9W=!tX$!#:\,8!#>3'!#tp05vQ5j!#xr%!#an'}!$+t+!#=s:5l!#m&+!#=U7U!#=U/Q!$>C'5Y!#uQ+!#=R;NO2S8j!#=R'!v47!#=O6H!#=O64!#d=<8j!#=O2Q!$AS1!sZ28i!s~-!$@;&O4O4fsQ5Dfr!#=2%P!$/m-Q8L!#KY$Q2;Q2;p-0f0Q7zg01\cS8kn0112;!$0[&i2M1e!}Y$Mg01]@S8lQ5Kf0O6Q8kQ8hQ8kf0O2S8m!~G&!#V/$:!sl&1!$>O$f0O1!sF$:i2N2b!#3^$NOBQ!$l\lG!$l\6!$[8,8n!$lb&!$^1~!$^1~DQ!$]_'!$lA08nO3S8o!xx$8o!}u+!$[6:O7O3!xA%!#P?$!wx%!#|R$4!s+$5Q1!'1z,!$uQ~!$uQV!vL<!$i:+!#5c+!#D?,!$aZ/VQ1Bf2f0O3!$iK0!s`$F!$iK/!s_&f3f1!sT$!$iO8F!sL&4!$um$!$iS-!#7#6!sR$5f!sP$O!$iW%OO!$iW6H!sS&6f4!sS%!%'T$!|HmL!|H9!tC$7f5O3S8pO2S8q!|O'!$#^~!$#^~!$#^+!$/>38!%Lv$8rO!$v488qO3S8s!|q%s!$v40GQ6_!t:1!#KG1PQ6!tj$!%4N2!#KY'6bQ5mfz!$f{+!tV%!#NV,8p!tI$6[Q2PQ6cQ2S!#L1&OOfuQ4B!$0w7!#[%$1!$ti$!$ta$!$tY$!$tS%0!~5~!~5T!wv2!#5V+!#O?+!#@m+!w$-!x5,C!zs&1!#@n,!~;0!sf$E!~;0!~i+!sZ0!~A9!~g+!sR0!~G-G!yo3!~s+!sX0!~M&N!~M8!~z+!sY1!$u0%1]\S8t!tg%f6!sI'g01^;S8u!s>%p!#3;-!#{`,8vf2O5O5!sa$!s[%_S8w!v:&Rp!|$%!v:-I!~c'!v:1S8!%DM'!zb$>f7O2S8yg01_nS8zQ6aO1S8{f4Q5FQ1@g01a6S8|Q1?Q8xg01aTS8}!#AP'1S8~!uX$7mQ7kQ!#k4+7oQ7qQ7s!#M{Va!#LU;8d!#LE=90!#LE4!$8e%8{O2O;Q1MQ1=!~u$?O1S91O1S92g01b4S93!vi'Q8{!#V@'4Q4qQ91!vi$?Q8y!vj$!sb$4!xy$!$8Y~!$8Y5Mf8!#LL0T!#7s~!#7sR!#[f6!#[\7!#7s+K!$+;5!zt$8!{a-9!%/;$96!#LY7!#3l$Q79!t31!#\:1QQ71p!%EA:!#7q$Q7;Q6Uf{!#7o+96O2S97!#7r/95O2O2S98Q76Q2PQ7<Q2S!#]&&OOfvQ4B!#~]4Q4f!$fR$!#NY>!$4S%!#JH098!#Jl+!$$--5X!$$-5!st/!$2\1!#e9'Q!$21'!$0w=97!$0L5O4fv!$bd/98Q5<O3S99!$Tx79:!$%^6Q5JQ5NQ5T!$&qD!s+%!#hX%!to1!#c}3f9!yH/;!wk%!$3\+!#i;+8OQ5|!#i&,!#h@6!#gD15X!#gD&!#ft'!#ehT9;!#ec?f0!#eb7!$,'&!w=3[O3Q5^Q!$f:39:Q5aQ99!$f56bQ!$ew%9!sv$!$em+!s|%<!x;$f0O3!t<$!sA-!w35;!w3/=!w3%>!sf,!#[?~!#[?3Qf<!#5k0X!#5k~!#5kR\p+01[p+01Zp!#qo&!#j]7!#5k+O!yS3N!w<&<!w</?!#5k$@!#5k5S9A!#[IEqQ5X!~B&3!{&?9?!#Wz/S9B!sK%!u6$O2S9C!{n>p!$cG%9DO2S9E!sj$S9F!|K$!}9&Z!tq7pQ4|!sS&G!sv3P!z-%H!#\V%!#Zn'}Q5oQ7!$>#$9I!#sNDx!t/&J!uF,UO2S9K!v+9!#\w$\!#\w0!s`+SO2S9L!t23!#vL&9MQ5kQ8RO!#]=>!tK$N!#]=SO!#jJ,9O!#3g+!#v_+!#]@39N!#]@34!#a5>Q9@!s~,5|Q6!$B-&9PO4S9QfzQ60fy!#4n%W!#L33!$f0,!#3W9:!#E|,2O2!#9N%RQ61O3Q!#gq~!#gq6Pf;!#3X0W!#3X~!#3XR!#3S1Xp!#w2:!#3X+N!#3X2MQ9=!#3F$SO!#gfWl!|M'!y}69>!ym,!{y5!~'2NO2S9T!yr+k!~u+!{f19MQ9E!$rK%!zh+}!zJ/!~L99GQ!#4N+!~-7[!~-1!$#''8R!#3T+!}h<TO2S9U!}hTN!#h#-S9V!ut'!#?8+!}h5!#~S3Q!%3X9!}h'S!}h-!#@N&O4O4fyQ5Bfx!}b&V!#h&55K!#h&-8kQ7z!#g}0!#gx$Q8lQ61!#gs'!#gi%S9W!#gl&!~Q&9RQ5KO3!$aX+9TQ!$a,-=!%;B$9XQ1=Q91Q9XQ!#NK'Wf0!#NJ01<g01neS9YQ1>Q1;g01oPS9Z!s1$209S9[Q1>g020WS9\f0O1O4O3S9]O2S9^Q2Vi2O2bsn1011!uB$21112O00!t''21WS9!''[$>f<O2S9`O1S9aO2S9b!$bj'9c!$bj1!xE%!$bK%!sD%92Q!#PK-!sx%;O2S9dQ9!tc$eO!sL$1MQ!us-f0Q!tw$!tq5S9fQ9bO3i2P1o!tW$P!tT&9_Q9dO1S9g!vs&9XQ6]Q!u#,Q5FQ9X!}V'gO2S9hO2Q!vd'Q!v_$Q!vZ$Q9\Q9e!vV%g022`S9i!t+$O6!w^,VQ9V!w_,f3!'2<3Q!~2$!$eS'!v=-6!$LO%9TQ6kO3S9jg0247S9k!s9$!$eL-9Xg025NS9l!tE,j!$&b'91Q9]!uU$OS9mO5S9nQ9h!$8j%9XQ!s5$Q9X!$f/+9AQ9QfzQ5D!#:J4Q!%G%;!$R/'!%Ff4!s;$4jO1S9oO!$T529p!s95!$T#$HQ9qO2O3S9rg026eS9sg027QS9tQ5K!$TS%!$aq-!sq$!sW$u!$b?,OO1S9v!sL-oO!$a|'5S9w!#P};9B!#5k+9FQ9b!#Bj,!#Ao&9PO4!&4$+!%G;4?O1S9xO1S9y!uW+2S9z!#>D6S9{!$Tj/9rO2S9|O!$Tj05DO2Q9|O3dS9}!$Tm/9r!$v#'9~!$Tp8!ud$O4O2S:0O!$Tp,!sa$:0O3dS:1g028=S:2Q10!tk'!tx%!zP&D!zP$!yw,mQ9aQ!#QY$1[g029WS:3Q1AO2S:4Q4RQ!s4$g02:@S:5g02:iS:6!wT$<Q9uf0!#8_6!s+-6YQ5!#Fd$!#:s,!#R@<=!#Iu,:7!#8[/S:8Q!#F6+!so'9H!#ET$:9Q70!xR+!#Co0!#F|&!#=$+QO2O2S::!#H,%!#Hm'}!#FA+S:;!$cLD!#J{$S:<!t/%!}v$O2S:=!u`9!#<}$]!#<}/S:>!zh-GQ6TQ9M!#=$?!t0$?!$<U+:@!tl9!#='4P!#~+6!#M0;`Q:?!#=$42!t5@!#Ba0OQ:7O3O2S:!yf$B!tA+!#L2':CO4S:DO4O5f{!zb&5DQ5_O3S:EfzQ2VO5p+01X!$TY'0!#YE%9{O2S:Ff0g02;YS:GQ:FO1O;Q6AQ!%+:'!#Gt~!#Gt,Rf=!#Gt0Y!#Gt~!#GtR]p!#TS4!$@27!#Gt+PQ:A!#G\5S:H!z&6!}O/:9!#<p&!#?G&=!$Lb$!}R-:;O4S:IQ2VQ:DO4f{Q9z!xY$!xW$!#:L'6EQ!%/$1!sZ%!tI0!|K2J!|K':@Q:C!yy%Jf{!#823EQ!#7z+S:KO2S:L!tQ5O7Q!%-e19z!%-e&S:MQ6NQ6P!$qjS7!$2q$p!|\0!#5i<>!#5i-N!}D1!#3o+!sl'::!#6k%!wK1>!wK2!%@#0!#4n&!#5w+!%z<$!#5t$!#KR,!#4K'O4S:O!#5tB!#X+%:P!#5t+WO2S:Q!uk9!#5t$^!#5t1R!yr,9JQ6]Q9G!#5t?!t0$S!#5t,T!tl9!#5t4Q!$4z7!#:S:`Q:S!#5t4Z!t5@!#5t0PQ:N!#Ua$S:U!#5q'!#9v+VO4O4f|Q:Lf{!zX&Y!#de3!%,v-!#5I$:HQ!{Y$!{77Q!%d3G!$r:7!#DK4EQ!$qs$O1S:W!#D0,:XO1!s$AS:Y!#DS%:YO2O3S:ZQ4gg02JZ!%;A,<O1S:[!#D&+!s~$!%#C+!%;\-!tN$!sA&!%cg/!$st$8!tG,\O1S:]Q!%cb$:]!tL%^O4S:_!#3q%!v[$!%Z`%2KLS:`!#Zp%:BQ68O3O1S:a!#3W3!t:'!$rO%:!%g&'S:cO2S:d!sX99xO1S:!+5;+:fO2S:g!#m|1:h!#4J7!#EF-:ZO2S:i!#EF1:LO2Q:iO3dS:j!#EF/:Z!#EF':k!#EF8!v0$!#EF$l!#EF-!sa$:l!sa$m!#oH8!~z5!}~3J!}~':TQ!{P'f0!{O>!#m6&:a!#>e%:LQ!%Tq':^O3O3S:n!sB-_O3S:o!#mR1:hQ5aQ:aQ:KQ:cQ:f!#mR%:^!$R$%!wt%p!s4'!wU$qO9O4Q:a!#mh/!y,,U!y,&!#mm0!sF+!~Z8R!#8'%!%yF,S:!&Q+$:sO2S:t!s{/!#aP~!#aP3VfA!#@Z0]!#@Z~!#@ZRap+0!#7U$_p+01^p!#ad9W!#@Z+T!wC3S!wC&!%}A,S:uO3S:vO2S:wO2S:x!%6q$:y!#A50z!#=uD9GQ70!#;@%{!$I%;!ta%:u!#960!#;n'YO2S:!%PP>p!#`%%:}O2S:!%U]%;0!#>62AO2O1S;!#>9&S;2!$c35!t,'5k!sm&3!t83UO2O2S;4!%1l%!#MF,4uQ:<O4O4S;5!#MFC6T!t/&6!u`,ZO2S;7!vC9!#>P$a!#>P0;8!sc,XO2S;9!u>4!#B<$S;:Q6JQ:P!s]%;!#>q;!tQ$<!#>q+;=!u59!#>q4T!#Mg7!#>q<;<!#>q0S;>O4S;?!%Jr5!s`/:w!t+-3Q9JO4S;@!uM%AO4S;!{=$@Q!%V2&:dQ!#9:3;Cf~!#6[%!'ib-3i2Q2K!$uJ$Q!#o%'!#4k@Q!|N&?!#o7,!#o9$!#;f%;D!#o;~!#o;<Uf@!#4i0\!#4i~!#4iR!#4d1]p!#4d5p!#h~$!#4i&SQ:sO!#n{V9M!|{,E!zP=!#43$r!#430!|_5!~l2SO2S;F!{%+G!#3{2@!#K30!%?11;:Q:~!#Jy%!{\+}!{>'O4S;H!#3O:;3Q:!$VZ9!#31$`O1O2S;I!#34,JQ!#K6':P!~n$<!#J^?YO2S;!+Cr&S;LO2S;M!w-7!~n7S!~n/S;N!}k+!%T#91`Q;K!%=w&;O!u,-PQ!%gc::!%{m&Q70!#A{%O4O4f~Q:df}!~A&[!#oZ/!#nn'Q!~>&;D!#nn1!%QH2q!%QC&!#fC$;QO2S;RO!%Q>/5<!#mB';S!%Q-5;!#PS$;S!$?G%5<O!%Q-0!sG&!%Q-$!s3$!%Q-6;QO3O3S;T!%Q'+!s9$!%Q'&;TQ5<!%Q'/:zQ!#5h&:g!#5L4!%LO>7B!#Kp1;U!#Kp%;U!v$%V!%L3/!&0W'4hO!%K~6!v]$Q;QO4S;W!$:zA!#>l75!$7F&S;XO4Q:|Q!#=Y&;5O4S;YQ2VQ!#8S$Z!ui%!w$&!#Lq,!#J~+O2S;[!#8V6!#Jj/;VO2S;\!#Jj2gO2Q;\!%>v2;V!%>v@!um$O4O2S;]!#Jd-!s^$;]!%K{V9JQ53!v3&^!#3K,pQ6]!s=&_O4Q!#?<+!sE';4!sE&`!#4a2B!#4a,S;a!#{l-!s+%!#@A&!#5\+V!}k%b!$}A%!#B2'}Q52!#?['c!#AJC!#DZ&;d!t/%!}t$O2S;e!xy3!#5?-b!#AJ/!#5l+;3Q6JQ;:!tL%f!#5<;!t0$g!#A%,h!tl9!#594U!#A%7!#Fd:`Q;g!#A%2i!#8b4!#:67!#?V'!$ZJ&!&Fq-3S;jO2S;kO2S;l!tV'!#Ed%S;m!#5k$p+01AQ;[!|$%!{\%]!#Y:5;TQ5<!#Y:-zQ!|]'!|>7Q4!%ltC!s;;EQ!+cY$S;n!#3p0O1S;!#v_4;p!#4,&p!#4,$q!%Y:3QO1S;r!#XZ+;o!#Xu/!#v<-!tB$!sm$s!%m8$;t!#4B/!#3T$!s2&;Q!#G-O{O2S;uO2S;!&:e&Q5uQ;>!#=}$!#F+$O4S;w!#4T8!vB-4>!u{3xO2S;y!#4fDqO2S;!%Yc2;[O2Q;!%Yc3;q!#4fAt!#4f'!%Yc/!s^$;!%YcQ!#4U$;XO4S;|Q;7Q!#3i&;cO4S;}!w=-fQ!}B2;_Q5hQ!|D'!{@2y!{@C!#<>$:}Q6>O3S;~Q;vg02<kS<0!t'$~!~{2Q:}O2!%@5&;vQ6@!sc$!%v9$!$$t%!x\%O6!|=0!xF&!wm7Q!%UVg:\!|+3!y9-<!s962!|I&<2!{Z$<3Q!%U47!sa$!|>&7IQ!#aS$!s/$!s]%4O2S<5!|6&!u]'7P!zL7S<6!zO0<3O2S<7!zO3yO2Q<7!zO3<3!zOA!tR$!zO$<8!zO/!s^$<8!%T/;!ytA!~3>U!xu&!#83,!zD1S<9!zG&!%AZ$!zF=!%T`&;!%T`,<4O!%T`$Q7TQ;!%T[&<4Q!%TP$Q!%TK$:zQ<6!#E3-fA!#E\$!#Pa~!#Pa,WfB!#Pa0^!#Pa~!#PaRbp!#^Q4!$Md6X!#Pa+UQ;kO2S<:!#]w$<!$Q]+!%@K9!#4_$!s2&`!%fz,!#4m%Q2VQ!xw+Q7P!xx;7!$6e%!%YZ1T!%YZ&!%Y]'<<O1S<=O2S<>Q2DQ<>!%Yb,<?!%Yb';uQ2DQ;u!%K<$<@O3Q!%Y]F7^Q<>Q;uQ!%Y0^!%XC$T!u7%!%XC'TO2Q<=Q1{!%UGQ<<Q1{!#hA%1{O2S<AO<OBS<BQ<?Q<@!%Wj_7g!uf&<B!%W9/iOBO<!%=i+a!%=i6a!%=i/<C!%=i;a!sW-!%=i-!+Gp$!%=i7}O4S<DQ<C!$j0%b!%=i1b!tB%E!%=i%U!%=i$<F!%=i+U!%=i4W!%=i6<G!$k$6BQ!$k'33!$j~+!%9%?;!s+$=Q8eO3S<HQ8AQ!%Rg$<HQ!%R\$Q8D!%9@<!wb$!%Q<3!xf$I!{W$I!%Q75[!%,7%!%<~G!%PV1T!%P6+:v!%PQ%<J!t9$JQ!%P<0:xQ:yO3S<KeQ<KQ!%P7$<!um$!#6p~!#6p,XfC!#6p0_!#6p~!#6pRcp!#6u4!$0-6Y!%O|P:<Q4u!#<U$6ZQ;XO4Q!#Og+!#=9&;b!#LT%!#=A+fC!#=6$!#78$!$PX1!#Pa&!#Qj+WO2O2S<L!#Qj$!#RA+}Q5Z!#PD%!$:SD!#T%%<M!#Qg+\O2S<N!sJ,!#Qg4c!#Qg0!#9H+6Q6JQ;3O!#_z>!t,$O!$PRSV!#@O2!&E;91`Q<O!$'R3!%TA4!#QY=U!#QY%C!#j12!tJ+!#Uj&!#I3&B!#;q%A!#;q%^!#;q3JQ!%Oz$!#={6!#gh+!#>,7p!$7H0Q;j!tf'fB!%Ot%!%PZ;!%6V2p!$s0'Q;!}W$!'C51!$s',p+01cf@f{fzf;!#9Q+b!#9Q6b!#9Q0P!#9Q;b!sW-!#9Q-b!#9Q<~O4Q<P!#9N%c!#9N1!zH$!#9K%VQ!,@H$!#9H&V!#9H4X!#9H5Q!%IT9<;f0O6!$U;$Q;1g02?GS<QfAQ!#;/2<EQ<FQ!#:7Tg01c]S<R!#:<8!%MP\=!%ME&<S!sVB=!%ME1S<TQ2UQ88O1Q<TO8!#;;@S<U!uW$v!%Q<'f!xm$VQ1sf!%Q0&!%je,CS<Wf0fHfAO2!#;EM2O6!%Mg$!%MZ/Q!%BR9Q!s+$N!sT,!%N80!%C0:!s\'i2R3RD!s;%Ri2S3BR!s3%S!%9zmK!%9z78vO2S<X!%9n&!&Y_~!&Y_~!&Y_=8!'OT$<!'zU:<XO3S<!'zU$<Z!%9n0FQ5x!t:1!#4i1OQ5mp!%9i8fzQ5zQ5ify!%$z+<!'z91!wE$O2Q5sQ2PQ5{Q2S!%^t&OOftQ4B!&Sm8!%E2N!%9u~!%9uP!%SZ;!%E6+!#9E+!%Hf-!x<+!%7`,!s-$1!%E4%!%9y/!sj$I!%6e/!%7R,!s-$2!%E>%!%9}:!%7=,!s-$3!%EH&!%:%-!%/}>!s-$4!%ER%!%:,'RO!%:,6K!sU&9!uS'!%E\%!%E^'!%:+':!u='f5O3S<[Q!%:--L!sC&:Q<[O3S<\!%:%+:O1!sk,7f6!s^+f;!u_'f6O3S<]!sx0M!sC&;Q<]O3f3O5!sw'7O1Q!%:u'Wp!$uv$!w6-!$|:,!v0%f7!w6'S<^!#<Y'9`Q8zQ9OO1S<_f5Q5FQ1@Q!%:e$<^Q!%:S&!#>D&\!#>D6\!#>D0`!#>D;\!sW-!#>D-\!#>D<xO4Q<`!#<c%]!#>D1]!#>D,P!#>D1P!#>D4R!#>D6!%;S=<_!%;S&92!$kq,Q<_!%;>99`Q!%;6'!wb+X!tl&!wb-O!wZ&=!z5'f8!wb,aQ1!$Qa$>f9O2S<bQ8z!$ZY+{O2O1S<cf6!wq1aQ8}Q1{!$yN$!wv,]!wv7]!wv1d!wv<]!sW-!wv/]!wv=yO4Q<d!wv&^!wv2^!wv-Q!wv2Q!wv5S!wv7!%A]Uf!%A];7y!%j?O!y,&c!y,7XQ<c!y,:<b!y,,!#^w'!#^o+K!#U+$!x\%eO1S<fO1S<gO1S<hO1S<iQ1`Q2NQ!sC%j!#kJ&!%E,$<kO2S<l!#_7'1`!s%&!sO&!xS&m!s3/n!s3/oQ!sd$!#_\JiQ<o!#^XRh!sZ-!s]+K!s]+Q8G!sS%S<pg01c9S<qQ<gQ<n!s[<<pQ<qQ<fQ<m!sJCeQ<!&XC$BQ<jO2O<!s$%Q<lQ<!&wJ&<lO2!#_--^!|E7^!|E1r!|E<^!sW-!|E/^!|E=zO4Q<r!|E&_!|E2_!|E%n!y>&;O2S<s!sJ-Q<s!|g-S!|g2S!|g5U!|gJ!#_Dc!s+%@Q8?O3S<t!s-$Q8A!#_c,>!wE$!{&$uO3S<v!#_]SQ1`Q8G!w`/w!s3,!#_}$!t-%x!#_r+!#_1'!$GB$!#_|Bi2T5cstr!#32$T!~r/!#`3'!&1;+!#84&P!#8+%>!#>T&f9!#84$S<yO2O1!}-$!#`A&!#?w$<y!u%$!s4%f9O2!u1$O3S<zeQ<z!z_,_!z_7_!z_1{!z_<_!sW-!z_/_!z_={O4Q<{!z_&`!z_2`!z_1<O2S<|!z_0|!z_-T!z_2T!z_5V!z_g!#Sg9<S!#RI+S!#RIB!t1$rQ<V!#R,-!yV/BO2O1f5!#R7G!yO0!uf'!xX$:O2O2S<}eQ<}!$ns~!$ns4Uf@f<!$GS~!$GS~!$GS7!$Y[<!#G6$f;!}:%~O3O2S=0O!#QJ%f;O2O2f;!%S4,PQ;L!t81!#RU1YQ:}p!%o2:p!%k_1;NQ;!'VN$!#QD+=0O2S=1!#QG/<~!x|$=2Q;IQ2PQ;OQ2Sp!#`85OOf~Q4B!$Cv4!%SLG!$J17=!$Iy6;GQ5!$I?-!$Hj6!$H11!$Uh'Q!$G^'!$FL==1!$FL:!%O5-=!%@|%=3!%SL7=4!$Fw6!%SLS!$ZMC!y]%!'gI%f=f<!ye$=!%X=$=6!$<~60Q5Z!%W+'!$C;$!v^48!w6-:!#h8+!$6~+!$UwC!{_2SQ=5!#i51!$Mt&!#i5&@f0!$Uf7!%SS6=2!%SS<=4Q5aQ=3!%SS?=3Q!%SS4=6!%SSM!%ip&?f>!#U%&!%SQ~!%SQ=YfDf@!#64,`!#64~!#64Rdp!#u94!#n%7!#64+W!yS3V!w1&!%mO&@f?!{M%!%'Q$=!'w''f?O2O2f?!$W8H:PQ5!~H'5!{+?=7!|]%9!|],!#tI+!s]'<L!#rq+!#v:%!%Si0!#u4&!#v:+X!{t%{!#vf/}Q5u!#tl%!%RkD!#x/$S=:!#v7+]O2S=;!uE9!#AW$dO!#v70!#xd&;dQ5hQ;!'Q`-!#v74!t,$<!#v7SW!#D:+!~a,6!$W&<=<!#v<3!$Lm1!sZ2=8!#3a,!#yp+!#3a$CQ60p!+$:$Vp!#EI$!#dj+!%RJI!s-'>f=!~N0S==!$b9$7h!#Gd&qQ6:O3S=>dS=?Q=>Q62Q1BQ6:!sD$M!&VP$dAS=@!$@p%!t<5!%uN&Af@!t<%S=A!zC%Bf0O2S=C!tC$!#w|$f1Q1qf0!$V~$2;Q!s~+!zp$1qO2S=!$d-&L!{7$!#Sb&!sS$!'h\%S=E!sz/0Q1NQ=A!-#>%6HO2S=FO2S=Gg01d^Q=AO1S=H!tC/=!$V]$S=I!t;%1!t5%Y!t8,1!u3%J!sF&MQ!#eR&S=K!$0%%=LQ7]!sX,2f1O2S=M!sX$S=N!#HM%=N!sd&3f2O3S=O!s>%g01f8!t4%f1n20!#8h&!%Ha$!%Ls&!&dI&=P!tq&=L!xs$=!s+$>S=Q!ut%!wW/!#h8&CfB!#ea%1O!$DVJ!s%~!s%-23O1!s$~1O1S=RO2S=S!&^5%S=T!{X&!s9$O3S=U!$k#~!$k#7]fHfD!#;C,d!#;C~!#;CRhp+01gp+01fp+01ep!$&Z:!#;C+[!#;C2Z!z7&!#nq&DfCO3S=VO3S=W!~x%X!#;F'CO2O2fC!#;FH;dQ5!'hh%!%dl:!#;F%WO2S=Y!#73-!#9e'`O2S=!$Y1>p!$Zz%=!'b\'9L!#;h&!$lF2!se'5!#:v&\!sp3\O2S=]O2S=^!#<#$!%6y+}Q75Q=!$38Ih!t/&_!u@,aO2S=`!u~9!#<#$h!#<#0!s`+_O2S=a!t24Z!t2&b!#:Y,p!#?Y&S=c!#<V?!t\$d!#<VS[!#<V-S=e!w:+!%_591`Q=d!#<Y3!%<s4!#<Y/X!#=Y/<M!#<Y-GQ5!zu$F!#<Y%c!#<Y-!#9u&Y!#9u%1BQ1Nf0Q=R!#:F$!#9r,!,9H&=V!#6i%!#\6$=fg01fXS=g!{z%=V!$k>'BQ1NQ=f!ss,!t<&!#<E/fDO3S=hO2!tP/Q8G!tQ>fDO2S=i!tS/jQ!tN%!su$!tM/1`Q=!#i`,!tZ5N!#j1&!t$$EO2S=k!#aW-!t2,l!sc&!tu&!#=;$!tl,=lg01goQ!sN$!#_q+j!#_q6j!#_q/=m!#_q;j!sW-!#_q-j!#_q;!xa$O4Q=m!#_t%k!#_t1k!#_R,^!#_R1^!#_R4`!#_RB7!+FM%Q2M!vV9n!vV&!s{$=n!s1,!s<,!wL2L!sg/!x'2!tX1f2Q7~O1!#`|&!yl$81g01hRS=og01i>S=p!&tq$igS=q!s1%j!#?N$c!tr+rg01k1S=sQ1BQ<<O2O3S=tQ!sa$Q!s<%!x5+S=u!s9'LO2S=vO3O3g01kZS=wO2!#bR&O3Q!&aA+lFS=!|L%!s+$!&wV$!~o$yf2!#tA&O4f!#tM'O4!#c/NR!$7{U!&wt$6O2S=zQ8AQ!#jz+!s}_=zQ8bg01ldS={!t6$eQ13Q1}O1O3S=|!t23!$:-\<t!#lz'!sS?<tQ!&d,'!yV$!$:3&O8O8!#f^Bi2U4__x!#X?$U!yy'r!#GN&Q1`f1!#mU$=}O3Q1sf3!+OM/q!{=%f3!|$9!'#`%=~!{@6!#gx-!s+$Uf0!#?p2d!#6C%RQ2^!#K[%>!sK&fMO2S>1fBfCfHO5!#hM,G!#hM4i2V!&yu%!#oP$V!#hX-!#6N,=l!#69$!#53'k!#536k!#53/>2!#53;k!sW-!#53-k!#53?HO4Q>2!#53%l!#531l!#53,_!#531_!#534a!#m_Gp-0!u4$!#mb1!~%&!}f%f!s6583O4O4S>!#n1C!#v%L!}j%|O2S>4!#v+%!#v1&C!}tg!|h%>4!$Cp&>5!su'g01mG!s`7f3O6O8S>6!|ZEW4__p!$:q$W!vr'!yn$<w!yn%<Vf3!#Q'%>7!{g4W!%vD$>1f7fBO4!{9-!$&wA!s+$:!s+/!#qF%!s4%K!sF4K!tr$!%vw&=!&jm$Q!#V89Q=C!sF$!#UP9!%/l%!#U=5E!s]/0Q=GQ!#Tk-I!s^%1!#T`1J!&lI&mkS>8Q=KO1!vP'9Q>8Q7]O!#Y-&=M!sR$S>:!{?&>:Q>8Q=O!sY'g01nD!#TJC!'>Q&>;!t[&>9!wU$!s+%0S><Q=T!t#$UO1!%2L+=[!%z<-!%z47d!%z4/!%wT9!#Fg%!%&d'IO2O1S>=O2S>>!%2{'>?!%y?5[!%v7&!sD%!%y?7HO2S>@!%y?$>A!%y?-9fQ!t/+!%xo,>@O1S>B!uN,6]!sN,!%xo0>BO2S>C!%xo=>A!%xo$Q9i!t#$!%xj-cQ=e!v=,f;!%xj4=[!%xj2[!%xj0=[!%xj$>DQ9k!s4$!%xe0Q!%x`'cQ>D!#6p'9mO5S>EQ>C!%xT+!s5$!%xT/!#VM~!#VM,^fIfE!#VM,e!#VM~!#VMRip!#VR4!$a46_!#VM+\!#=[2[!#=[%IQ=hO3S>F!#=^$GO2Q=iO2fDOMO6!#SA<!s+$<MQ6!#R;$Q!%rv:!tD%>F!#Pf/S>HQ=!'jQ1pQ=^!#Ro$>IQ9C!#Up&!%P81!#TV&!#U_+]O2O2S>J!#U\$!#VG+}Q8SQ!#Sb$S>K!#U_D!+36%>L!#T}+bO2S>M!uN9!#>6$iO!#U_/!#XN'=\Q9LQ=b!#U0?!t,$!&>/T!,p^/!#U,'!#ZV:`Q>!&>+4!#Xz+!sZ7>G!s~,!#Y@,S>O!#U0$HQ5Dp!&ql$Vp!#_P$!#}w%9rQ!&$F=!xc/>IQ>>!xR-!wh'!t2,9z!t28O7S>PQ9}Q9~Q:1Q!%~L3d!#42&]!%~L3>=Q!#|Y$!%~<,Q:5Q!%~2N=:Q7!&|$%!%lZ:!#Ve-JQ1WO3S>Q!{e2RQ>!%HG1pQ>J!z@&S!x<$!#^W%!%>#0!z\'!{e,^!{e%T!#^C%!&|d,!z?+S>U!%WeD!#]:%>V!{e,cO2S>W!u[9!#Ue,!uM-X!xO,=_Q9CQ=\!{h@!t0$Y!%=A+>!&J':!{k4]!{k7!#42;`Q>Y!{k4!%Or?!#6+2\Q>Q!#5w$[O2S>!+Mz&!#3j-]O4S>^O4!%}k$IQ:E!{/%!%}}&e!%}}3>PO2S>_f0Q:GQ>_!%}x~!%}x>_fJfF!#;1,f!#;1~!#;1Rjp!#;64!$#16`!#;1+]Q>[O2Q=kO2fEOMO6S>!'}56!};/>!'p[&!#Cv'J!%U?0;7Q>UO4S>aQ2VQ>^!#4T$I!#4T%H!#4T%e!#5`'!%}w4!s`%!tO0!|=16J!|='>ZQ>]!yk%!uW$IQ:L!t58O7Q!%}A[=cQ8S!{'%;9!{jDf!$\:&GfFO3O3S>c!|\1!#3/+!sp'>!%ZC$!vw3K!vw2!$yA0!#4-&!#57+_!t4%{!#5c/}!#3c+O4S>d!%KOB!+=1%>e!#54+dO2S>f!uo9!#Uf,!#54,g!yF-LQ6]Q=_!#54?!t0$h!#54,i!tl9!#544^!#547!#9f:`Q>h!#=y4!+K+N]Q>c!$$X$S>j!#?9'!#96+kO!#lC%J!zH&I!zH&f!$6]3!%}K4>`Q!{,BQ:ZQ!%zB'!sR'!%ui%!%f+&>\!%eX&>l!%g'7>m!|1<jQ:kQ!%wv:!yS5!xW3J!xW'>iQ!v%-!%-z$!v$=!$9_&>lQ:nQ!%wU3>mQ5a!sC$!%wU3:pQ!%w?%>lQ!%w?7>j!%w?U_!}y&MQ1X!$-8'!%w1~!%w1>cfNfJ!#9k,j!#9k~!#9kRnp+01!yf$!#ag$p!#}Y9d!#9k+a!w43`!w4&NQ1nO3S>!,X&$>oO!#}9&IO2O2fI!#}9H=_Q9K!#7T%e!~2?>n!~f1!#5F'fO2S>p!~s>!u<$!#3u+!#7]1N!#7]0!s}+^O2S>q!u-7pQ9!$:h$S>r!t63b!#7{+!$9Y+}Q:QQ>VO!#}NF9C!t%&s!tY,gO2S>t!v;9!#7x$nO!#}N8eO2S>!&d03!#;e&6JQ>e!#88?!tH$v!#O0Sa!#856!%y#:1`Q>v!#853!$>}4!sZ/>oO2S>!+i6&Q:=Q>LO!#}:,MQ;Cp!${-$Vp+01i!#}:-i2X2K!'3@$X!%v<I^!{Z&!$s8&HfGO3!#3q1S>x!$7[$<!+K0$BQ1{!#\G%68O2S>yO3S>zdS>{Q>z!#c~%>yQ!#cG':`Q!$;6<!vu&!tL$OQ2E!#n]&|!#:{$}f0!#`V$~!$;<1{!#dj,!t//!v[$!$n]%?0!$;A->}!ta2!%@w%O1S?1!$;F0>|g02Kj!s-%MFQ>|!#o1+o!#o16o!#o1/?!#o1<o!sW-!#o1-o!#o1?LO4Q?!#o1%20!#o1020!#o1,c!#o11c!#o14e!#o17t!$>%&Q!'t^'!s4$!'t^$=F!sV'S?!#k?%!'sv%!'tF$6H!'tF+!vc$?!'t=/!se,!z[$?!#pH4f4!#}5$?!#i?'VQ81Q=o!#|H2<<O1S?4O2!s?'tQ!#|F$Q!#|A8!#q3A2Q=y!}M$!#q0A!#oF+!#p=X=!$h<+>4Q<uO3S?5!#q?g=Q8bQ!#{uK!%6PH!#}#+;!%J^'!#{NH!s+$!#{F&<V!#36$f1Q1`f!$gj&Q1sf!,Kj0qf3!z$$f3!y@$!#z}JfT!#=0&!#3P+k!#3P%YQ2w!#3P$fIfJfO!#zw/!#zT$!#rj:Vi2Y!#{'%!#r[$Y!s+$!%7t+2S?6!#4%1>|!#3P'7Q!+]3$2NVS?8!#4O0!tz1b!tz&!$kf&LfK!#6z&!%N?$?9O1S?:!$GX'!$IV%!sl1c!sd&QQ2Z!sc0;!#s<%!}c$!sd%?9!#rG$?<!tf,?;O1S?!$L7$!#rL&2O1Q?9O1f0O4Q?<Q>;Q><f0Q>0Q1{f1O3S?>Q>8!#8\%!s<$O3S??!#r5-!#>x'fO2S?@Q!+_P,!#rB7o!#rBVP!w:%AO2S?B!#rB'?C!#rB5f!+`:&!sD%!#rB7OO2S?D!#rB$?E!#rB1!t/+!#rB,?DO1S?F!uN,6]!sN,!#rB0?FO2S?G!#rB=?E!#rB+?D!#rB0n!uB2!%j2%!#rT+E!#rT4?@O2!+c#';!uz-!#rT&?@!%kO$?HQ9k!s4$!+b3&Q!#rT1nQ?H!#rT0?IQ?G!#rT+!s5$!#rT~!#rT:ifTfP!#K\+20!#K\~!#K\Q24p+023p+022p+021p!#Kp9j!#K\+g!~>3f!~>&!%yn&PfOO3O3S?JO3O2S?K!#Ke'!z|$LO2fOOMO6S?M!#H]<!s+$>sQ;e!#Hc$?NQ!$F~:!t]%?JO!#Kk8lO2S?O!#FQ=p!#H<%?PO2S?Q!#Kq7T!}}%R!#Kt%S?SO4Q!#[1+!t&1:!&Z$%?T!t53h!#7C$U!#Km$!#]v+}!#Ky,pQ:=!sf&VO4O4S?WO4S?!+bcB;!+Na%?!+bc,mO2S?!$]^9!#Bx$4!#\~0?[!sc,kO2S?\!t54!+s-%?]Q6J!u%-!vU%S?^!#LC?!t_$_!#]U+?!+c&Kg!#LF6=!$`2<?_!&%~1?aO4!#p05!s]/?KO2S?!+d&'!%Z@-!#S/%S?cO4S?dO4S?e!#L`&SQ:dp!%Jm$Vp!#Gg$!$sc&!&xO@!s%%!&[?3!&$y5?f!s95g!%wV%?gO2O3S?hQ9sQ!&x=/!&ZP,!sg$!sM$iQ!&$\$5S?j!#gs/!yx5?[Q!xo+?]Q?BQ!xM%S?kQ?`Q?eO4S?lO4S?m!u~%!wD&!&5b-!,B;+2S?n!vE8O7S?oQ!%xW-?hO2S?pO!&5h1dO2Q?p!%xW2?h!%xW@!u]$O4O2S?qO!%xW,!s^$?qO3d!#x@4o!#9v&PQ6>!#x@0?AQ!#x@@?i!#x@C?c!ys$!yg$rQ!#~M:!#jI-UQ2iO3S?s!#5;0?!$X'3?U!s~&t!#4q2U!&6r-?uO4Q!#WE1?!+\/3i!}[%v!#4]%!#5E'}Q>q!xz+w!#YOC!#7j'x!#3d+nO2S?y!uo9!#4I$5!#4I1zQ!#7l'?TQ6JQ?]!#3r?!t0${!#3r,|!tl9!#3r4h!#3r7!#9t:`Q?{!#3r2}!#n|7!xK:!#55$?s!#;t$~!tA-;Q?VO4S@0O4S@!,+c$5p!%vB$!&_^$dQ5_O3!}3%!#xb%20!#xb3?oO2S@2!#xb$@2O1O;!#A9%?MQ!}r'!}S:!&6zB!&,u1!#5/7!s/2!s%+}!#5%1@!$gK,S@4!sD1O1S@5!s956!#5\%@6O2O3S@7!&D^81OQ!sd$!&7O+!&ia-!t:$!sA&!+rq$@3O1S@8!&He%@8!t'%9O4S@:!%+\A!#@8>`Q?!/g;$!%E''@;O2S@<O2S@=!~6-OQ!#?H&?WO4S@>Q2VQ?lO4S@?!#6j84Q!+]L+O2S@@!#6j9!#6g/@7O2S@A!#6g1?nO2Q@A!#6g2@7!#6g@!v8$O4O2S@B!#6g-!s^$@B!&7iP!#5n$;_!#5;$!#4]&!#3s6!~w2!#5L1Q!#5L%!#33$S@CQ?|Q!|Z%!|X%!vG%S!vG%20!#t'6<Q6=Q?b!&M:+@9O3O3S@DQ@=Q!&8$$@D!#411Q?bO2Q@;!~,$@=Q6@Q?b!yc$9O3Q6;Q?K!sD%!&7~+?MQ!xL'!x,:!&A@`!s2%|!|K,!+f#4@F!s95G!|q'G!{l%H!|q0!&AB-!sd$!&AB8@E!|q0<k!|i&!%BT%@IO4S@J!|i0!{[%!xG&kQ!#DZN!s|$2S@K!#DX,!#D/&?dO!#h{'S!%s\%!#?z6@L!|91HO2S@M!|92@@O2Q@M!|94H!|9BJ!|9+N!|90HO1Q@N!|9W!v-:Q?~!y}$S@O!#<<-@P!|e=!|2%!t0/;_Q=`Q!#:t&@0!v_,T!v_&!|NFP!|N-I!|N%QQ@K!|N'!/QU2Q?P!%Hc&2Q@K!|N$P!|N$I!&AP'!xW&6O5!&:]%?MQ@L!#XK%2uQ!&:V~!&:V0jfUfQ!#U;%S@Rp+021!#U>~!#U>R5!#UC41op!#UC5!#U>+hQ?~!#Th'PO2S@SO2S@TfPOMS@U!zP9!yn%!zV&t!&:\,!y|F!~0>h!$b8$@V!#Bn/!zO/S@W!zRG!&;\&!y9&e!y95!x''!uXJ!tz%2tO2!u`<!sR&!#F>1]!#F>&?|Q!u2Q!#rF&24!#rF524!#rF/@X!#rF:24!sW-!#rF,!#Ui$!#rF;QO4S@YQ@X!#rI%5!#rI1!tE&Z!#rL%hQ1RO2S@[!#rO+h!#rO4j!#rO5S@\!%Q>9!#q14q!s+$rQ=uO3Q=v!#pyB=y!$ms-S@]!$bt`!$bh$4!w9+^!$mY8!#q5K@^!$kj%@;O2!#oD+!#o>N!#o;&<x!%48'!#oH%!sz%!#nq<!#KY+!-qb&[Q2~!#k}%33fLO3!#nf,!%fEB!#kE$?LQ@<!#{''@SQ!&:|~!&:|0kfVfR!#eS,2!#7;~!#7;R6!#7@5!#n$$p!#7@0!#7;+i!wl3h!wl&VQ2m!$$#%@_!#7]'QO2S@`O2S@afQ!&;_F?VQ=;!#6_$!$M}9f0!#W#/!,Te1pQ?!,YX%!sY/!#7]%!#5v%!$2O0!#Uk&!#Vt+j!#CB$!&fh%!#WK+}Q=a!#63%!#VqC!#YU&@c!t+%!vt$O2S@d!uK8!#4k%6!#Vq/!#86,!#Xh/!/i8$Q?TO!#V}>!t<$e!$16Si!#A%%!#;,&!#C`=@e!$113!#h`2!sZ1@_O2S@f!t%+!#Zb&!#9s&U!#9s%T!#9s%1!#9s3J!$/b%1`Q@S!#=&%g!#3w'!zbE!s-%R!&=L/3S@!#j5$@i!{N-f0O2Q@`!#4[$!tH$!&R#1hQ2NQ?4O1S@jO2S@!#@H/!%q|$!%an$!#w$$@l!#Dz'lO2S@m!%q}'@VQ!s4$!%qMI@kQ@V!&R'eh!tx%5!&R'&hO2Q@jQ<k!%rQQ?4Q<k!%pk&kO2O<OBQ@mQ@m!s;&@m!%q$/25!#>t65!#>t0n!#>t;5!sW-!#>t-5!#>t?RO4Q@n!#>q%6!#>q1!}+$!%iJ+RO2S@o!sJ-Q@!$3A$!#?8$j!$2^1j!#?54l!%iJL!$zi4!#>L,!%&'@v!&Q>+!%ps+!#=W&<uO3O3Q@^!&QTI!#=T4Q<x!{8%f0Q=}O2f1O!&QY'!#=I'!{K+XO2O1p+0!,%M$!%j>P!&Qt1h!%po5g!#hU'!$'Q&!}x2p!#Y]%@m!%pw,!}C'!~l$!sI$2S@q!}^/@gO2Q@SO2O3eQ?~fF!%&>'@qQ@T!#>r+iQ!#>r~!#>r0lfWfS!#>r,3!#>r~!#>rR7p!#>w4!xg%p!#>w0f0fR!#>0G^Q>q!#8_%!$Vy32v!#9R+!#<%+!sJ'@!&S#5W!#>%/t!sY0!#<{&!#>%+!#78$!#=~$!#>U'}Q=Z!#<L%!#=~C!#@;&!#={&!+W1$!#;C6!#3r$7!#=x1!#@M&!#?l0f!'zH$?!,o+?20O2S@r!#=xSj!#=x2!$iE91`Q@r!#=x4!+/;?!#<g1i!}e&WQ2p!#DK$!tE,!#B&,!#><$V!#><%U!#><%2!#><58Xp!#F692!zG<p!$+w0!tf%@hfQfVfRp!$Qr0p!$ds/!&T%<Q@!s[$!&T+7p!&As%27f!uF$!&G'$fKfJOZQ@a!&PA,@O!s3-?AQ<QfPQ!#R;2@ZQ@[Q!#QC7<UQ<Wf0fWfOO!&MEQQ?RQ<QfT!t=W[fPO!&N\a212X!s+$K!s2-X!s>1012X!#cX%>x!%0P$!$Lm:>~!%1m1!$L%-?0!%1m-!$Ki-?1!%1m0>|Q!$?^,?7!s^%!$?I'?:!%1~%!s4%;!$=g,!s:'9!%_0$@s!s7'=!$>a,g02OR!$>4+@sQ=PQ=QQ?>Q??!%Zz~!%Zz7hfSfO!$\[,o!#9\~!#9\R!~17!~#9!#=c'f!#4'2e!#4'%SQ2aO3S@!/#[$@uO2Q2fO2fN!$\TH>r!$4I&!$1e<!#?G$t!#6$0!$4&4!sZ%?!,Y='!s6%!#s1'S!$\=0!#}V1?]Q?Q!#:I%!#NR'}Q<NQ?c!#:I>?T!#a-+!#:173O!$[G8j!#9I'?^Q6JQ!$7t$!#:+:1lO2S@!$[6Tf!$$z7a!sY;Q@!$[64!%/\4!sZ/@u!s~,;eQ>s!#9j-RQ:gp!&T^$Vp+01n!$[3-!#D&&!&M{$MQ!%U~${O!%Wl/2f!#Q=%wfD!#Dk+w!sN$!#6[M!%En9!%EGa?5Q8AQ!,/C'!#aA'!%ChD!s+$!%C`1x!uK%!%CU<33f7fK!%CUSX!#9D%!#8`G!&`+9!sJ%!&`b7!%DKD!&a$DZ3ZL!&=i$Zi2[3ZL!sH%[i2\3RD!u5%\!s+$Ri2]3BR!s9%]!s+$!&aNnO!&aN7<\O2S@x!&aN&V!$mN~!$mNR!&7+6!,@17!#7q+M!#7q2LQ<\!#7d$yO!&aN8@xO3S@!-~D$@z!&aN0J!#4\5SO2S@!$6[&!tW1!&791SQ9!t}$!/4%6!tk$!&b#&!#5,/!%^~,O2Q8Pf}!&7p+!u;%!#90,<\!sL$!#7;,1ZO1!-wk1@!$7K&Q2S!-^Q&OOfxQ4Bfw!#4m%U!#4m-!&bUAi2^2d!s>%^i2_2b!s2%_!%Jc$i2`1l!$Ut$`!|#%2112J12`!sL$`i2a2b!t&%a!sX%!sS8fgfEfAf5f1O5Q5W!{ihC!-t57~O2S@|!{h'J!{h~!{hT!x?$!-yV;!+w`-!{h+A!{h3@f~!$mH%!{d8|O3S@!-~I$@}OMf0O7f0i2b2HP!wj$bi2c3ms'!s3$cO:i2d3_H!#Ml$d!y>%!x4&2011000010121!%PI,!#6%$2!sLCi2e4DPOS!s4$e!sTEf3_H6!s3$f!sS'1!tO?3!tuH4!tGEg3_H5!s3$g!sSEh3_H!|E%h!sSEi3_H!|x%i!sSEj3_H!}/%j!sSEk3_H!}&%k!vKCi2l3_H!s3%l!t$Em2_H!s2$m!sR?2!sR$n4ROOM!sT$ni2o3FR!s3%!+MV$5i2p2H!#?+$pi2q2H!wY%qi2r2fc!s2$ri2s1F!s1$si2t2t!xp%ti2u2t!w[%ui2v2t!w:%vi2w2t!vq%wi2x3s4v!s3$xi2y2a!{+%yi2z2a!so%zi2{2a!so%{i2|2a!so%|i2}2a!so%}i2~2a!wA%~i302a!vx$30i312a!v7$31i322t!sJ$32i332t!sJ%3i342t!sJ%4i352ra!s2$5i362d!|s$3!tX%;i372dp!s8$7i384file!s4$!-s>$8i394rsa!uF$39i3:2t!sT%:i3;2g!s2%;i3<3sp!t?%<i3=2l!w3$3!&0:$=i3>1s!s7$>i3?3m!xF%3?i3@4s0st!s4$@i3A1!wF$3Ai3B1k!s1$Bg02@Z!#6%?!#7,6!#6?~!#6?0Q1TOFei3C4GZSP!u&$Co").
Qed.

(** The bytes after a cell string's NUL, to the cell's end, reach the aligned word holding the NUL (musl's strlen
    reads it whole): the cell is 16 bytes, 16-aligned. *)
Lemma cell_str_slack : forall m A (cb : list byte) (str suf : list Z) (k : nat),
  bytes_at psegs m A cb -> length cb = 16%nat -> A mod 16 = 0 -> firstn k cb = gz_bytes (str ++ 0 :: suf) ->
  exists sl, bytes_at psegs m (A + zlen str + 1) sl /\ (- (A + zlen str + 1)) mod 8 <= Z.of_nat (length sl).
Proof.
  intros m A cb str suf k H L AL E.
  assert (LS : (S (length str) <= 16)%nat).
  { pose proof (f_equal (@length byte) E) as LE. unfold gz_bytes in LE.
    rewrite length_map, length_app, length_firstn in LE. cbn [length] in LE. lia. }
  rewrite <- (firstn_skipn (S (length str)) cb) in H. apply bytes_at_app in H as [_ H].
  rewrite length_firstn in H.
  exists (skipn (S (length str)) cb). split.
  - replace (A + zlen str + 1) with (A + Z.of_nat (Nat.min (S (length str)) (length cb))) by (unfold zlen; lia).
    exact H.
  - rewrite length_skipn. unfold zlen. Z.div_mod_to_equations. lia.
Qed.

(** Case 1 from 0x16cec (sz in s3): the cell of [sz] bytes (16 on the stack), zeroed (harness patch 03), the copy
    of the input at [S], the NUL, gzputs, the cell's end; a negative result ends the call. *)
Lemma c1_tail : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre d1 : list Z) dp'
    (sz S : Z) (ra t0 t1 t2 a0v a1 a2 a3 a4 a5 a6 a7 s4v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  zrd_keep_law psegs addr zrd dblocks -> zri_keep_law psegs addr zri iblocks ->
  gzputs_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ d1) -> frm0 fc ->
  croom k r -> (k <= 1)%nat ->
  1 <= sz <= 16 -> Z.land (sz + 15) 48 = 16 -> S = dp + zlen pre -> dp' = dp + zlen pre ->
  implM psegs
    (gbind gops (h_vla_open hops (VZero (vla_peek sz d1)))
       (fun s => gbind gops (gzputs gops gfuel r (upto_nul s))
                   (fun x => let (f, r) := x in gbind gops (h_vla_close hops) (fun _ => gret gops (f, r <? 0)))))
    s (at_join k c s0st m00 lo sp0 gp tp rsav dp' d1)
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0v a1 a2 a3 a4 a5 a6 a7 (wz S)
             (wz sz) s4v (wz 26) s11v (wz (zlen d1)) (wz (Z.of_nat k)) (wz 79) (wz (bv_unsigned sp0 + -144))
             (wz 67464) t3 t4 t5 t6)
        F (wz 0x16d60) fc None m (seg_rom psegs)).
Proof.
  intros until fc. intros ZRDK ZRIK GZPUTS HW FRM ROOM HK SZ A16 HS HD.
  pose proof HW as (ENV0 & FACC & ENV & GZF & MOK & API & CELLS & DATA & DRNG & CLI & DPOS & DLO & DLEN & LO & AL
                    & SPB).
  pose proof LAWS as (L_mi & L_stk & L_sep & L_perm & L_own & L_push & L_pop & L_fl & L_frefl & L_ftr & L_fmono
                      & L_above & L_csep & L_cw).
  pose proof (L_stk _ _ _ _ _ _ _ ENV) as ST. pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
  pose proof (stk_lo_nonneg _ _ _ _ ST) as LO0.
  pose proof (STK FGzputs) as STK0.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR.
  rewrite unsigned_lit in ST by lia.
  pose proof (munch_refl [(lo, bv_unsigned sp0 + -160)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  assert (ZP : 0 <= zlen pre) by (unfold zlen; lia).
  assert (ZR : 0 <= zlen d1) by (unfold zlen; lia).
  assert (ZA : zlen (pre ++ d1) = zlen pre + zlen d1) by (unfold zlen; rewrite length_app; lia).
  pose proof DATA as SRC0. rewrite gz_bytes_app in SRC0. apply bytes_at_app in SRC0 as [_ SRC0].
  unfold gz_bytes at 1 in SRC0. rewrite length_map in SRC0. change (Z.of_nat (length pre)) with (zlen pre) in SRC0.
  rewrite <- HS in SRC0.
  assert (LD1 : Z.of_nat (length (gz_bytes d1)) = zlen d1) by (unfold gz_bytes, zlen; rewrite length_map; reflexivity).
  assert (SB : 0 < S /\ S + zlen d1 <= lo) by lia.
  clear DATA.
  eapply implM_evt; [| intros ms' HP; exact HP].
  carve_frame 4096%nat ST.
  do 6 step.
  rewrite (unsigned_lit (sz + 15)) by lia. rewrite A16.
  repeat match goal with |- context [bv_unsigned (Z_to_bv 64 (bv_unsigned ?x + ?k))] =>
    rewrite (unsigned_lit (bv_unsigned x + k)) by lia end.
  rewrite (unsigned_lit 16) by lia.
  replace (bv_unsigned sp0 + -160 - 4096) with (bv_unsigned sp0 + -4256) by lia.
  replace (bv_unsigned sp0 + -160 - 16) with (bv_unsigned sp0 + -176) by lia.
  lstep.
  step. if_cases K2; zify_cond K2.
  { exfalso. rewrite !zb_signed, !unsigned_lit in K2 by lia.
    rewrite !(proj2 (Z.ltb_lt _ _)) in K2 by lia. lia. }
  (* the copy length: min(dataLen, sz - 1) *)
  set (nz := if zlen d1 <? sz then zlen d1 else sz - 1).
  assert (NZ : 0 <= nz <= zlen d1 /\ nz <= sz - 1).
  { subst nz. destruct (Z.ltb_spec (zlen d1) sz); lia. }
  set (nn := Z.to_nat nz).
  assert (NN : Z.of_nat nn = nz) by (subst nn; lia).
  (* the probe piece, the cell's [sz] bytes (zeroed by memset: harness patch 03) and the rest of the 16 *)
  set (szn := Z.to_nat sz).
  assert (SZN : (nn <= szn - 1 /\ 1 <= szn <= 16)%nat) by (subst szn; lia).
  lazymatch type of FR with rw_cells _ ?mm ?A [C8 ?z; CB 4088 ?j] =>
    pose proof (rw_cells_split_CB psegs mm A [C8 z] 4088 j [] [4072%nat; szn; (16 - szn)%nat] FR
                  ltac:(cbn [sum_nat]; lia)) as FRS
  end.
  clear FR. cbn [app mk_CB_cells] in FRS.
  lazymatch type of FRS with rw_cells _ ?mm _ (?c0 :: ?c1 :: ?c2 :: ?c3 :: []) =>
    pose proof (rw_cells_app_elim mm _ [c0; c1] [c2; c3] FRS) as [FRP FRC];
    pose proof (rw_cells_app_elim mm _ [c2] [c3] FRC) as [MZ R2];
    clear FRS FRC
  end.
  cbn [cells_size csize Nat.add] in MZ, R2. nat_lits MZ. nat_lits R2.
  replace (bv_unsigned sp0 + -4256 + 4080) with (bv_unsigned sp0 + -176) in MZ, R2 by lia.
  pose proof (bytes_at_firstn _ _ _ nn SRC0) as SRC.
  assert (LSRC : length (gz_bytes (firstn nn d1)) = nn).
  { unfold gz_bytes. rewrite length_map, length_firstn. unfold zlen in NZ. lia. }
  do 5 step.
  lazymatch type of MZ with rw_cells _ _ _ [CB _ ?j0] => call (memset_z (bv_unsigned sp0 + -176) szn j0) end.
  all: try exact MZ.
  all: try (rewrite unsigned_lit by lia; reflexivity).
  all: try reflexivity.
  all: try (rewrite unsigned_lit by lia; subst szn; lia).
  all: try assumption.
  lazymatch goal with H : rw_cells _ _ _ [CB _ (repeat _ _)] |- _ => rename H into MZ0 end.
  lazymatch type of MZ0 with rw_cells _ ?mm ?A [CB _ ?zs] =>
    pose proof (rw_cells_split_CB psegs mm A [] szn zs [] [nn; (szn - nn)%nat] MZ0 ltac:(cbn [sum_nat]; lia))
      as MZS
  end.
  clear MZ0. cbn [app mk_CB_cells] in MZS.
  lazymatch type of MZS with rw_cells _ ?mm _ (?c0 :: ?c1 :: []) =>
    pose proof (rw_cells_app_elim mm _ [c0] [c1] MZS) as [DST Z1]; clear MZS
  end.
  cbn [cells_size csize Nat.add] in DST, Z1. nat_lits DST. nat_lits Z1.
  step. step. step. if_cases K3; zify_cond K3; [| step].
  all: do 3 step.
  all: lazymatch type of DST with rw_cells _ _ _ [CB _ ?jk] =>
         call (memcpy_z (bv_unsigned sp0 + -176) S nn (gz_bytes (firstn nn d1)) jk) end.
  all: try exact DST.
  all: try exact SRC.
  all: try exact LSRC.
  all: try (rewrite unsigned_lit by lia; reflexivity).
  all: try (left; unfold zlen in *; lia).
  all: try assumption.
  all: try (rewrite ?Z.mod_small in K3 by lia; rewrite NN; rewrite unsigned_lit by lia; subst nz;
            destruct (Z.ltb_spec (zlen d1) sz); lia).
  (* the cell as one byte array, then the harness's NUL at [sz - 1] *)
  all: lazymatch goal with H : rw_cells _ _ _ [CB _ (gz_bytes (firstn _ _))] |- _ => rename H into CPY end.
  (* the zeroed rest of the cell and the 16 bytes' tail, as one cell *)
  all: lazymatch type of Z1 with rw_cells _ ?mm ?A1 [?z1c] => lazymatch type of R2 with rw_cells _ _ ?A2 [?r2c] =>
         replace A2 with (A1 + Z.of_nat (cells_size [z1c])) in R2 by (cbn [cells_size csize Nat.add]; lia);
         pose proof (rw_cells_merge psegs mm A1 [] [z1c; r2c] []
                       (rw_cells_app_intro psegs mm A1 [z1c] [r2c] Z1 R2)) as REST
       end end.
  all: cbn [cells_bytes cbytes app cells_size csize Nat.add] in REST.
  all: clear Z1 R2.
  all: lazymatch type of REST with rw_cells _ _ _ [CB ?kk _] => replace kk with (16 - nn)%nat in REST by lia end.
  all: pose proof (rw_cells_CB_len _ _ _ _ REST) as LREST.
  all: lazymatch type of CPY with rw_cells _ ?mm ?A [?c1] => lazymatch type of REST with rw_cells _ _ _ [?c2] =>
         pose proof (u8arr_of_rw_cells psegs mm A _ _
                       (rw_cells_merge psegs mm A [] [c1; c2] [] (rw_cells_app_intro psegs mm A [c1] [c2] CPY REST))) as U
       end end.
  all: cbn [cells_bytes cbytes app] in U. all: rewrite app_nil_r in U.
  all: clear CPY REST.
  all: step.
  all: lazymatch type of U with u8arr _ ?mm ?A ?bs =>
         pose proof (u8arr_store_ok psegs mm A bs (sz + -1) _ U
                       ltac:(rewrite length_app, LSRC, LREST; lia) eq_refl) as SOK end.
  all: step.
  all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mm (Z_to_bv 64 ?E) (le1 ?v)) _) =>
         change (write_to_mem mm (Z_to_bv 64 E) (le1 v)) with (write_to_mem mm (wa E) [Z_to_bv 8 (bv_unsigned v)]);
         lazymatch type of U with u8arr _ _ ?A ?bs =>
           pose proof (u8arr_write psegs mm A bs (sz + -1) (Z_to_bv 8 (bv_unsigned v)) U
                         ltac:(rewrite length_app, LSRC, LREST; lia)) as U'
         end
       end.
  all: clear U.
  all: store_done.
  all: do 3 step.
  all: apply evt_done.
  (* the model learns the cell, then gzputs(file, cell) *)
  all: lazymatch goal with U' : u8arr _ ?mm ?A (upd (gz_bytes (firstn _ _) ++ ?jr) _ ?x) |- _ =>
         replace x with (Z_to_bv 8 0) in U' by (f_equal; apply unsigned_lit; lia);
         replace (Z.to_nat (sz + -1)) with (Z.to_nat (sz - 1)) in U' by lia;
         destruct (cell_vla_bytes d1 sz nn jr ltac:(lia) ltac:(rewrite NN; reflexivity) LREST) as [VB1 VB2];
         destruct U' as [UB UW];
         pose proof (bytes_at_firstn_b _ _ _ (Z.to_nat sz) UB) as UB2;
         rewrite VB1 in UB2;
         set (J := map bv_unsigned (firstn (Z.to_nat (sz - 1) - nn) jr)) in *
       end.
  all: assert (D1R : Forall (fun x => 0 <= x < 256) (firstn nn d1))
         by (apply Forall_app in DRNG as [_ D1]; rewrite <- (firstn_skipn nn d1) in D1;
             apply Forall_app in D1 as [F1 _]; exact F1).
  all: eapply (VLA_OPEN _ _ _ _ _ _ (bv_unsigned sp0 + -176));
         [ exact UB2
         | split; [cbv beta iota; subst J; rewrite zero_junk by (subst szn; lia); apply vla_bytes_zeros|];
           rewrite VB2;
           apply Forall_app; split;
           [ exact D1R | apply Forall_app; split; [subst J; apply unsigned_bytes_range | repeat constructor; lia] ]
         | ].
  all: cbv beta.
  all: set (bs := vla_bytes (vla_peek sz d1) J) in *.
  all: assert (BV : exists suf, bs = upto_nul bs ++ 0 :: suf)
         by (apply upto_nul_prefix; rewrite VB2; apply in_or_app; right; apply in_or_app; right; left; reflexivity).
  all: destruct BV as [suf BV].
  all: assert (BSR : Forall (fun c => 0 <= c < 256) bs)
         by (rewrite VB2; apply Forall_app; split;
             [ exact D1R | apply Forall_app; split; [subst J; apply unsigned_bytes_range | repeat constructor; lia] ]).
  all: lazymatch type of UB2 with bytes_at _ ?mm ?A _ =>
         assert (CSTR : bytes_at psegs mm A (gz_bytes (upto_nul bs ++ [0])));
         [ rewrite BV in UB2; change (upto_nul bs ++ 0 :: suf) with (upto_nul bs ++ [0] ++ suf) in UB2;
           rewrite app_assoc, gz_bytes_app in UB2; apply bytes_at_app in UB2 as [UB3 _]; exact UB3 | ]
       end.
  all: assert (LBS : (length bs <= 16)%nat) by (rewrite VB2, !length_app, length_firstn; cbn [length]; subst J;
                                                rewrite length_map, length_firstn; lia).
  all: assert (LUB : 0 <= zlen (upto_nul bs) <= 16) by (unfold zlen; pose proof (upto_nul_length bs); lia).
  (* the string's slack to the aligned word, in the cell *)
  all: pose proof (cell_str_slack _ _ _ (upto_nul bs) suf (Z.to_nat sz) UB
                     ltac:(rewrite upd_length, length_app, LSRC, LREST; lia) ltac:(Z.div_mod_to_equations; lia)
                     (eq_trans VB1 (f_equal gz_bytes BV))) as SLK.
  (* the handle is untouched by the cell's writes *)
  all: lazymatch goal with |- implM _ _ _ _ (MS _ _ _ _ _ ?mc _) =>
         pose proof (gzf_local c s m mc file r sp0 tp lo ZRDK ZRIK ENV GZF API MU WM ltac:(lia)) as GZF1 end.
  all: assert (ROOMS : gz_room r (zlen (upto_nul bs))).
  all: [> eapply gz_room_mono; [| exact (proj1 ROOM)];
          assert (0 <= Z.of_nat k * 2 ^ 61) by (apply Z.mul_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia]);
          assert (2 ^ 32 = 4294967296) by reflexivity; lia | idtac
       | eapply gz_room_mono; [| exact (proj1 ROOM)];
          assert (0 <= Z.of_nat k * 2 ^ 61) by (apply Z.mul_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia]);
          assert (2 ^ 32 = 4294967296) by reflexivity; lia | idtac ].
  all: eapply igb; [eapply (GZPUTS r file (bv_unsigned sp0 + -176) (upto_nul bs) ltac:(lia) ROOMS API) | ].
  all: try solve [eapply L_push; [exact ENV | rewrite !unsigned_lit by lia; lia
                  | rewrite unsigned_lit by lia; apply (munch_weaken [(lo, bv_unsigned sp0 + -160)]);
                    [intros ? [Hx _]; split; [exact Hx | exact I] | assumption]
                  | assumption | assumption]].
  all: try solve [split; [split; [exact GZF1 | reflexivity] |];
                  split; [split; [exact CSTR | apply upto_nul_range; exact BSR] |];
                  split; [reflexivity |];
                  split; [rewrite unsigned_lit by lia; lia | split; [exact (env_wr_okf _ _ _ _ _ _ _ _ ENV) |]];
                  split; [exact SLK | split; lia]].
  all: try solve [rewrite unsigned_lit by lia; lia].
  all: try solve [rewrite unsigned_lit by lia; Z.div_mod_to_equations; lia].
  all: try solve [assumption].
  (* gzputs's return: the handle after it, the cell intact, the frame and env since the case's start *)
  all: intros [r' rr] s' ms' POST.
  all: destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F'
                         & fc' & m' & E & FRM' & ENV' & FRAME' & KEEP' & (RES' & RNG' & STEP' & API')).
  all: subst ms'. all: cbn [fst snd] in ENV', RES', RNG', STEP', API'.
  all: pose proof (gzf_after _ _ _ _ _ _ (r', rr) _ _ GZF1 RES' STEP') as GZF'. all: cbn [fst] in GZF'.
  all: destruct RES' as [A0 _]. all: subst a0'.
  all: pose proof (mode_after _ _ _ _ _ _ _ _ GZF1 GZF' STEP' MOK) as MOK'.
  all: pose proof (hroom_after _ _ _ _ _ _ _ _ _ GZF1 GZF' STEP'
                     ltac:(split; [lia | assert (2 ^ 32 = 4294967296) by reflexivity; lia]) ROOM) as HR'.
  all: pose proof (gzw_sign rr RNG') as SG.
  all: pose proof (rw_cells_of_u8arr psegs _ _ _ (conj UB UW)) as CELL.
  all: rewrite upd_length, length_app, LSRC, LREST in CELL.
  all: replace (nn + (16 - nn))%nat with 16%nat in CELL by lia.
  all: apply (frame_carry0 _ _ _ _ _ _ _ _ FRAME') in CELL; [| rewrite unsigned_lit by lia; lia].
  all: lazymatch type of FRAME' with frame _ _ _ ?mc _ _ _ =>
         pose proof (L_fl c s m mc (wz (bv_unsigned sp0 + -160)) [] lo ltac:(rewrite unsigned_lit by lia; exact MU) WM ltac:(do 3 eexists; split; [eassumption| lia]))
           as FA end.
  all: pose proof (L_ftr _ _ _ _ _ _ _ _ _ FA (L_fmono _ _ _ _ _ (wz (bv_unsigned sp0 + -160)) _ _ _ FRAME'
                     ltac:(rewrite !unsigned_lit by lia; lia) ltac:(intros ? Hxx; exact Hxx))) as FRAMEC.
  all: assert (ENV2 : env c s' m' (owned r') (wz (bv_unsigned sp0 + -160)) tp lo).
  all: [> eapply L_pop; [exact ENV' | exact ENV | rewrite !unsigned_lit by lia; lia |];
          rewrite !unsigned_lit by lia; pose proof (stk_of_rw_cells _ _ _ _ CELL) as K1;
          cbn [cells_size csize Nat.add] in K1; nat_lits K1;
          replace (bv_unsigned sp0 + -176 + 16) with (bv_unsigned sp0 + -160) in K1 by lia; exact K1 | idtac
       | eapply L_pop; [exact ENV' | exact ENV | rewrite !unsigned_lit by lia; lia |];
          rewrite !unsigned_lit by lia; pose proof (stk_of_rw_cells _ _ _ _ CELL) as K1;
          cbn [cells_size csize Nat.add] in K1; nat_lits K1;
          replace (bv_unsigned sp0 + -176 + 16) with (bv_unsigned sp0 + -160) in K1 by lia; exact K1 | idtac ].
  (* the cell's end, then the join or (r < 0) the exit *)
  all: replace (ret_pc (wz 93636)) with (wz 93636) by (apply bv_eq; vm_compute; reflexivity).
  all: cbv beta iota. all: apply VLA_CLOSE. all: cbv beta. all: rewrite GRET. all: apply implM_ret.
  all: subst S dp'.
  all: step. all: step. all: if_cases K; zify_cond K; cbn [snd] in K.
  all: first
         [ replace (rr <? 0) with true by (symmetry; apply Z.ltb_lt; apply (proj2 SG); exact K);
           step; apply evt_done;
           eapply join_stop; [exact HW | exact FRAMEC | exact ENV2 | exact GZF' | exact MOK' | exact API' | exact FRM'
                             | exact HR']
         | replace (rr <? 0) with false by (symmetry; apply Z.ltb_ge; apply (proj1 SG); exact K);
           do 3 step; apply evt_done;
           eapply join_gen; [exact HW | exact FRAMEC | exact ENV2 | exact GZF' | exact MOK' | exact API' | exact FRM'
                            | exact HR'] ].
Qed.

(** Case 1, gzputs(file, input): a 16-byte cell with a copied prefix of the input and a NUL at [sz - 1]. *)
Lemma case1 :
  zrd_keep_law psegs addr zrd dblocks -> zri_keep_law psegs addr zri iblocks ->
  gzputs_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 1.
Proof.
  ltac2:(KReplay.run1z (kr_t_HarnessCase ()) [] "#-2?p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g02P4g001IS10p,3ptrp,2DSp,4addrp,3zrdp,7dblocksO6g02QMQ!sR-I!sR0ip,7i!sR-Rf!sR$2St!t'0!s\$2Clp,4gopsp,5gfuelg002Vp,8stack_of!tT2!t-%5d_tinp,6d_toutp,5i!s7&i!s7&!t|'!tZ,p,3envp,5framep,5wr_okOFg003jS11!t[&2Stg004IS12g004lS13g005JS14Q!s%1g005oS15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g006TS1=Q12Q13Q!sP%>O1S1?O1S1@pB1000S1A!tP$Q1Ag0076S1BQ1<!s%%g007TS1CQ1<O1Q1=g0084!vp3O3O1S1DQ1B!s%'CQ1BO1!sl+!s%Mg009BQ!ut$9nS1E!uk$!uc&FO1S1GQ1<O2!uG'!ug$HO1S1Ig00:SS1JfRg00:mS1Kg00;LS1LO1O2g00;kS1MQ1Bg00<ES1NfEg00<eS1O!t3$E!s+'!t<&PO1S1Q!s2%RO2Q1O!sA%3g00=CS1S!ys@!yT%8GZ_STACK!y_u6clientfSfRfQfNfMfKfJfPfOfIfHfGg00>WS1TQ1BfFfEO3S1UOOg00?7f3O1g00@@!u23fVfKO5f2Q!uR~!uRPVfUfTfQfP!uV$SfRfLfKfJQ!uM%IfHO3!uJ$ASS1V!sk%fWfVfUg00AnS1Wg00BNS1X!u@%Q1BO2O1S1YfQfOfRO7Q1V!tD'!s_$TfUfSfQQ1WQ1X!{2%!sX%Z!sR&!t1&TfSg00BnS1[!vC5!uV5fMO6g00D@S1\Q1;g00DfS1]g00ECS1^Q1;fQO2S1_g00EmS1`!~R2Q!{a%aO1S1bO1!s$%S1cO2O2S1d!uB+g00FKS1e!#5P<!#5+ifTfSfLfMOB!tD%G[S1f!ye4MO4!sE%HoS1g!sE=JBS1hfSfQfNO3!s9%KVS1iQ10fSfKg00LdS1j!xe&JfIO3S1kO1!sf'N3S1l!#4$&!s7$TS1mg00O0S1nf0O2S1og00ONS1pf0Q!~O&4Q1:!vg%qO1S1r!vl%si201xpB0120S1tQ1k!tb$!zS,WfTQ1d!te$OjS1u!tD$kO2S1vO5Q1VQ1pQ1nfKO2!s3$mQ1]fKQ1vO2fR!s:&pQ1vg00Q6S1w!t\'!#3|%x!s6$E!s%-5!x]'yO1S1zO1S1{O2S1|!t/-Q1]fR!}I-!#4]%4!s%=q!s|'}!yf'!s5%~O1S20O2Q1_!t-&M!uW$NQ1_!sz$8O1S21O2Q1nO3!tL$_Q1wQ!u/3FO1S22O1S23!t%$2S24O2!s$?g00QSS25!#:%%0!}8$Dg00RaS26O2S27g00SAS28g00TUS29!sQ$O1!{M6!#=r$4h!#=y,fNg00U_S2:g00V<S2;!#:E&g00WNS2<!#81&fJO2S2=O3O9fUg00XfS2>!#5h~!#5hLYfXfWfV!#8D%PfOg00Z;S2?Q1]fLQ!zL&!|6$KfJO3S2@O2S2AO2!sB%g00ZXS2BQ!ut,Q2=O3S2CO2O2Q2COMg00[5S2Dg00\@S2EfIQ1\Q1;!y~$^Q1;fRO2S2FQ!#4/$!tV$HfGfFfR!sO%fMO2fEfDfCfBfAf@f?f>!si+fL!#<8'2O2!sW&LO2f=!sI'!t+$G!s4&!u1%!s?%u!~]$O2S2H!s;'g00]KS2IfYO1!sO,!|P26O1S2JO1S2K!{O&2S2L!uK,2FQ!#6q1!sT%M!{}+2N!t{,!|h1E!s21!s%+9!|e/!s$02S2Of<f;f:f9OOf8!u?,k!v8+!sL$Pf7g00_;S2QQ1<O1S2RfTg00_]S2SQ10O1O7O7f0!#:4%!y1$Q1YfSfQfT!#:z0ZfYfWfXfVfTQ!#:j0ZfWfVQ!#:eIPO6!xy3TO2S2T!xy&S2UfRfU!t-$Q!#9}~!#9}&WfVfOfPOB!t?$!#9x4PO4!s@$g!s@<hfVfTfQO3!s4$iQ10fVfNQ!#9d'MfLO3S2V!#9d%Q!#9_%tQ2V!#8f1ZfWQ2UfN!};&2VO2S2W!#8a-N!#8a-NQ2WO2fU!#8a'2WQ!#7z3U!#7z020O2Q2T!#7?12TQ!#77/2TQ!#6jB!y2/[fZfX!y6$U!y22[!yh%!y2IQ!y25UO2S2X!y2+YfSfV!y2~!y22XfWfPfQ!y2<Q!y2<!s@'hfWfUfR!y2/WfO!y2,NfMO3S2Z!y25Z!y22[fXQ2YfO!y2'ZO2S2[!y2/O!y2/OQ2[O2fV!y2,[!y25V!y27X!y23X!y22X!y2BQ!#<o,27Q28Q!#<URRQ2:!#9U/!#<F+NO2S2\O3O9fYQ!#<A~!#<AN]f\!{j$W!#K5%SQ!#<<$P!#<</OfNO3O2S2]O!#<9%Q!#<41\O3S2^!vb%^OMQ2DQ2EfM!{{3!~u$_!#<&&UfT!#LB$fV!#;Q%QO2!#O$$fF!#<2&!#<&+P!#<&5PO2fAQ!#;w+]O!#;w0!#:Y-2If]O1O2Q!#;E/_Q!#:~%2O!#=C$f=OOf<Q2Pf;Q2RfXQ!#9f1!#3@%]f\fZf[fYfW!#3@1^f[fZ!#3@JT!#3@4XO2S2`!#3@'afVfY!#3@~!#3@0[fZfSfT!#3@;T!#3@;!s@'hfZfXfU!#3@-ZfR!#3@+QfPO3S2b!#3@4b!#3@1^f[Q2afR!z2'bO2S2c!#3@-R!#3@-RQ2cO2fY!#3@+c!#3@4Y!#3@6`!#3@2`!#3@1`!#3@B!xl+_f\f[!xlKU!xl5YO2S2d!xl+efWfZ!xl~!xl2\f[fTfU!xl<U!xl<!s@'h!{z$V!xl/[fS!xl,RfQO3S2f!xl5f!xl2_f\Q2efS!xl'fO2S2g!xl/S!xl/SQ2gO2fZ!xl,g!xl5Z!xl7d!xl3d!xl2d!xl@!#9+dV!#9+<RO2S2hO3O9f]!#9+~!#9+Oaf`f_!#5>$!#HH%!#9+$T!#9+/SfR!#9+$i!#9+:hO3S2j!vb%j!#9+'Q!{y3ZO2S2k!#9+&YfXfPfOfNfZ!#8S%UO2fM!#9@%!#94%!#9++T!#9+5TO2fE!#9+,i!#9+1RO!#9+/a!#9+4k!#9+,!#OQ%OOf@Q2Pf?Q2Rf\Q!#Kl6af^f]!~zKW!~z5[O2!u|,\!~t~!~t2_f^fWfX!~t<X!~t<!s@'hf^f\fY!~t/^fV!~t,UfTO3S2l!~t5l!~t2bf_!v53\O2S2m!v8'V!z&'lO2S2n!#36-V!#36-VQ2nO2f]!#36+n!#364]!#366m!#362m!#361m!#36@!w|~!w|/`f_fXfY!w|<Y!w|<!s@'hf_f]fZ!w|/_fW!w|,VfUO3S2o!w|5o!w|2cf`!w|3]O2S2p!w|'W!w|'oO2S2q!w|/W!w|/WQ2qO2f^!w|,q!w|5^!w|7p!w|3p!w|2p!w|>!#82dZ!#82<VO2S2rO3O9fa!#82~!#82Oefdfcfb!~Z$]f\f[!#82%X!#82/WfV!#82$s!#82:rO3S2t!vb%t!#82'U!x|3^O2S2u!x|']f\fTfSfRf^!#7Y%Y!#_R%OfN!#8:&!#82+X!#825XO2fI!#82,s!#821VO!#82/e!#824u!#82,!#KY%OOfDQ2PfCQ2Rf`!#820!~2~!~2,bfafZf[!~2<\!~2<!s@'hfbf`f]!~2/bfZ!~2,YfXO3S2v!~25v!~22ffc!x43`O2S2w!x4'Z!y$'vO2S2x!~2/Z!~2/ZQ2xO2fa!~2,x!~25a!~27w!~23w!~22w!~2?!va9]!va<!s@'hfcfaf^!va/cf[!va,ZfYO3S2y!va5y!va2gfd!va3aO2S2z!va'[!va'yO2S2{!va/[!va/[Q2{O2fb!va,{!va5b!va7z!va3z!va2z!va<!#5kd^!#5k<ZO2S2|O3O9fe!#5k~!#5kOifhfgfffc!}?$`f_!#5k%\!#5k/[fZ!#5k$}!#5k:|O3S2~!vb%~!#5k'Y!xz3bO2S30!xz'af`!#og%b!#5:%]!#Y;%!#ow'fN!#5k+\!#5k5\O2fM!#5k,}!#5k1ZO!#5k/i!#5k330!#5k,!#H@%OOfHQ2PfGQ2Rfd!#5k2!|o5_!|o<`!|o+ffdfa!|o/ff^!|o,]f\O3S31!|o431!|o2jfg!vs3dO2S3!#Gn'^!wg&31O2S33!|o/^!|o/^Q33O2fe!|o+33!|o5e!|o632!|o232!|o132!|o=!vE9a!vE+gfefb!vE/gf_!vE,^f]O3S34!vE54!vE2kfh!vE3eO2S35!vE'_!vE'4O2S36!vE/_!vE/_Q36O2ff!vE,6!vE5f!vE75!vE35!vE25!vE:!#44db!#44<^O2S37O3O9fi!#44~!#44Omflfkfjfgff!#C,$!#44%`!#44/_f^O3O2S38!#44937O3S39!vb$39!#44']!xx3fO2S3:!xx'efd!#gZ%f!#3[%a!#TC%!#gj'!#{Q&!tb&!#443`O2fQ!#44+!to%!#44,^O!#44/m!#444:!#44,!#DB%OOfLQ2PfKQ2Rfh!#442!|S5c!|S+jfhfe!|S/jfb!|S,af`O3S3;!|S5;!|S2nfk!vY3hO2S3<!vY'b!|S';O2S3=!|S/b!|S/bQ3=O2fi!|S,=!|S5i!|S7<!|S3<!|S2<!|S;!v%%kfiff!v%/kfc!v%,bfaO3S3>!v%5>!v%2ofl!v%3iO2S3?!v%'c!v%'>O2S3@!v%/c!v%/cQ3@O2fj!v%,@!v%5j!v%7?!v%3?!v%2?!v%8!#3Tdf!#3T<bO2S3AO3O9fm!#3T~!#3TOqfpfofnfkfj!#@n$!#3T%d!#3T/cfb!#3T$B!#3T:AO3S3!$/o$3C!#3T'a!xv3jO2S3D!xv'ifh!#b&%j!~{&e!#Oe%!#b:'!#r{&!tb&!#3T3dO2fU!#3T,B!#3T1bO!#3T/q!#3T4D!#3T,!#B'%OOfPQ2PfOQ2Rfl!#3T2hfmfkfh!|7/nff!|7,efdO3S3E!|75E!|72rfo!v?3lO2S3!$2~'f!|7'EO2S3G!|7/f!|7/fQ3GO2fm!|7,G!|75m!|77F!|73F!|72F!|79!uq+ofg!uq,ffeO3S3H!uq5H!uq2sfp!uq3mO2S3I!uq'g!uq'HO2S3J!uq/g!uq/gQ3JO2fn!uq,J!uq5n!uq7I!uq3I!uq2I!uq6!#3$dj!#3$<fO2S3KO3O9fq!#3$~!#3$Ouftfsfrfofn!#?b$!#3$%h!#3$/gff!#3$$L!#3$:KO3S3M!vb$3M!#3$'e!xt3nO2S3N!xt'mfl!#\x%n!~O&i!#Lz%!#]0'!#lw&!tb&!#3$3hO2fY!#3$,L!#3$1fO!#3$/u!#3$4N!#3$,!#@w%OOfTQ2PfSQ2Rfp!#3$2!|#$qfi!|#,hfgO3!{|4!sB%ifhO3S3O!|02vfs!v:3pO2S3P!v:'j!|0'OO2S3Q!|0/j!|0/jQ3QO2fq!|0,Q!|05q!|07P!|03P!|02P!|07!uX5jfiO3S3R!uX2wft!uX3qO2S3S!uX'k!uX'RO2S3T!uX/k!uX/kQ3TO2fr!uX,T!uX5r!uX7S!uX3S!uX2S!uX4!~`en!~`=jO2S3U!~`$u!~`~!~`Qyfxfwfv!~d$qfpfo!~`&l!~`0kfj!~`%V!~`;UO3S3W!vb$3W!~`+i!xr3rO2S3!$;B&!t?$!#Ym$r!~/&m!#KN%!#Y}'!#gM&!tb&!~`4lO2f]!~`-V!~`2jO!~`0y!~`5X!~`-!#@'%OOfXQ2PfWQ2Rft!~`3!{f1lfkO3!{c2zfw!uo3tO2S3Y!uo'n!v|0mfl!v|%Z!{l/n!{l/nQ3ZO2fu!{l,Z!{l5u!{l7Y!{l3Y!{l2Y!{l5!uB/{fx!uB3uO2S3[!uB'o!uB0nfm!uB%\!uB/o!uB/oQ3\O2fv!uB,\!uB5v!uB7[!uB3[!uB2[!uB2!~-er!~-=nO2S3]!~-$y!~-~!~-Q}f|f{fz!~2$uftfs!~-&p!wl0ofn!wl%^!~-;]O3S3_!vb$3_!~-+m!xy3vO2S3!$:0&!t?$!#Wg$v!}U&q!#J$%!#Ww'!#ch&!tb&!~-4pO2fa!~--^!~-2nO!~-0}!~-5`!~--!#?1%OOf\Q2Pf[Q2Rfx!$'G2!vY,z!uU3wO!#b,'q!v_0pfoO3O2!{J/r!{J/r!sT0qfp!w5%aO2fy!{^,a!{^5y!{^6!tZ%xO2S3b!{h3b!{h2b!{h3!tn+s!tn/s!tn0rfq!tn%cO2fz!tn,!$;k5z!tn<yO2S3!$6/23!$6/13!$6/0!}Vev!}V=rO2S3e!}V$}!}V~!}VPp+01Bp+01Ap+01@f~!}c$yfxfw!}_&t!w`0sfr!w`%fO!}_:eO3S3g!}_%g!}_+q!{03zO2S3h!{3'yfx!#Ur%!{Y&fu!#H_%!#V&'!#a;&!tb&!}_4tO2fe!}_-fO!}_1r!}_0!un$!}b5h!}b-!#>3%OOf`Q2Pf_Q2Rf|!#<j2!{0$u!{0/v!vN0uft!vN%iO2f}!{0,i!{05}!{0<|O2S3j!{03j!{02j!{01!t_+w!t_0vfu!t_%kO2f~!t_,k!t_5~!t_<}O2S3l!t_3l!t_2l!t_-!|gez!|g=vO2S3mO3O9!xE$!|j~!|jTFp+01Ep+01Dp+01C!|t'}f|f{!|p&x!wg0wfv!wg%n!|p;mO3S3o!|p%o!|p+u!|p3~O2S3!$4d'}f|!#Sb%~!|?&y!#Fo%!#Sr'!#^W&!tb&!|p4xO2fi!|p-n!|p2v!|p4F!|p5p!|p-!#<u%OOfdQ2PfcQ2Rp+01A!|s3!{,$y!vD0xfwO3O2O2!sW$!{,+!sI/yfxO3O2!{>4!#5I$!{A:!su&S3q!{D3q!{D2q!{D/!tL5zfy!tL<C!tL?BO2S3r!tL3r!tL2r!tL+!|he~!|h=zO2S3s!|h'F!|h~!|hTJp+01!y|$Hp+01G!|r1!#:r,!|t&|!we0{fz!|t%t!|t;sO3S3u!|t%u!|t+y!|t2!t?$O2S3v!|w&!tK,!#R#$!sG$!|O&}!#Ei%!#R:'!#\W&!tn&!}$4|O2fm!}$-t!}$2z!}$4J!}$5v!}$-!#<>%OOfhQ2Pfg!}$&E!#:u5!vK-|f{!{2<F!{2?EO2S3!$5P23!$5P13!$5P+g00a2!{4a!wF$!{7=}O2S3xO3O9S3yp+01I!{:~!{:TMp+01Lp+01Kp!{I'!{?$!#9=2!{:%p!{E$!wp/~f}!{=%z!{=;xO3S3{!{=%{OMS3|!#3G1!v5'3|O6!{[&|!{[6FO2S3}!{[-!tl%!#Dm$!sG$!s[%p!#6O$!#Zt%!{d+!sx+!u:&!{a3!s=$O2fp!{d-z!{d2}!{d4M!{d5}!{d-!#;0%OO!#|,+O!$xc3!$xo1!$y2&22O1S3~O1S40!$xt+S4!$y,1S42O2S43fj!|i&H!|i,!wK%!%6t~!%6tNp!z-5!#6G+!z%,!#6e+!#6V,!z+%!wj$f0O3OO!#hU$!sV+B!#h['!sU$f1!#h^&!#]A/!sP$f2!#]D$m!xz&D!{6/!tE$f3!#>$+KO2!#4K1!sZ$f4!#4N'g00bDS44!{4$5!#3RdH!#3R<5O2S45!#;c&O!#3O~!#3ORSp+01!z>$Qp+01Pp!#3c9I!#3O+F!vt3Ef5O3O2S46!#3R945O3S47!|l$47OM!#36&p!#;9+!#39/LO2S48!#39%S49!tY1!#=H,!sS$!~f,GO2S4:!#G[&!#QU'!#3H-F!#3H-S4;!sc,FO2S4<fv!#3N+!uF%!#3N,5!#3N3SO1O2S4=!#3Q/48!#3Q%S4>Q2O!#4z&OOfqQ43fp!~O&N!#<:,3i214DLENpB1121i223DLO!s3$2i234DRNG!s4$3i244DATA!s4$4i252HW!s2$5f}!#38~!#38R!#:;;!#BY+!#Br+!#Bc-!#:>%Q1W!yS$!#3;0!sY$A!#3;/@!sP-!#3A8A!sH-!#3G,C!{-3B!sN-!#3M%J!#3M7C!sO/!#3S&cNS4?!#3S3g00ddS4@!#3XC!#3>+7g02T>S4A!sZ/4hopsg02UVS4Bg02VnS4C!{2$7O1S4D!t`+2O1O3S4E!}3,!tJGXQ1DQ1BO2S4F!tP%XCS4G!#5^E!#5W,g02YRS4Hf0O1O8Q4F!s~+!sn'Q27O2f0!tbGg01P@S4I!t\%Zg!v'4O2Q4Ig00g!uVF!wN$hKS4JQ1DQ26f2g02DXf1Q1nO2O4O7pB0000O9i262x0i271fi281rn2001126000120127128!%D:%4KO9i291s!s6$9!#8'$N!#8'~!#8'R!#7~1Op!#7~5!x$$!#8'+E!#;y3!{R/S4LO2S4M!sK'!z2'S4NO2!s5+MO6!#8'%B!#8'5KO2S4O!#8''P!tY1!#b<&!sP$Q4<!#7q0!#kd&!t{,!#7s-Q!#7s+EO2S4Rfu!#7s,!u0$S!s4'NO2S4T!#7r/R!u@%U!#7r0O!#7r'VQ2O!#El&OOS4WfpQ43fo!#7u%M!#7u&g00iKS4XQ1H!tn$E!%>S64!s%:!#D}3!s%3PO1S4Y!#Dp$Z!#Dy&[!#E--\!#E?0!s$5S4]g00inS4^Q1HQ4]O2O3S4_g00jag00kMQ4XQ1GQ1OQ23O1S4`Q4^!s7&!t,$2O3!sI'n!sA-[O1S4a!sD+3Q1QO1S4bQ4aQ4^Q!s/$!t:%cO4S4!$;@$6O1S4eQ2Dg00l?S4fQ1<Q!s+@g00ll!%A8$4gg00mYS4hQ1<fqO2Q4gO4Q!s5%xO2S4i!s8/~O2S4j!sr'g!s<%Q4T!s^&S4k!sQ'!zT$O2S4l!tN1!sZ+R!t:1|O2S4m!sL32O!t$+nO4!t&/BO2S4o!uX7!sb&fv!sa+p!tB'<O2S4q!t34L!sP+r!t1/AO2S4s!u592G!sZ+t!t>&zO2S4u!tT3s!sN+vO4!u9$2R!wd=!s\'w!s\+w!t^,!~W$x!vg4U!sR&!u1/IO2S4y!t&9u!t&+z!s8&{O2S4{!sN3t!sN+|!t',Q4PO2!u0>Q4Q!xF1}O2S4}!sL4V!u'6@O2S4~!s}:S!s}1yO2S50!u%3r!u%'51!w3%O4fpQ26!{Z%n;S52Q1;Q!#4f'1nO2S53O3S54!s9'O!#3P<!s+'!#QN$S5!%Jw$1S56!~~257O2S58!sy4!#4T,4!sN$9O1S5:O1S5;!sc,<O2S5=n010!s#$20000S5>!#6#4O7g00nhS5?Q1=Q1IO1S5@!v%$IQ4_O2S5AO2Q1MQ5@g00oBS5BQ10Q43O2Q5AO3dS5CQ5?Q26g00hkS5DO2S5EQ1M!s9$10DS5FQ4_O1Q5D!sU$GQ!t:&Xg011DS5H!#A'$5!tJ$JQ4hQ5IQ4JQ!s?$Q4dQ4eO4O2S5K!tX&Jg0120S5L!s~&K!s~$Mg012aS5N!wp$144S5Og015<S5PQ2D!|?=!s+$51Q50!y4&~Q!#42$x!y^4q!sH&}Q!#3R2CO2S5Q!sW1!}-&Q4:O2Q!~v%!#3t'tQ4{Q!{|%!~-E!#6>$S5R!t>,LO2S5S!{I4=!{z-!#64'pQ4mQ4z!}8/9!}8B;!|9+!#7P4>!t2-!#519!#No,!#QY,!#IQ0!t0+uQ!#5-&O4fqf0!#N[72i2:1ypB012:!}D%Q!}?'g016CS5TO3g016hS5U!s>$3g017MS5VQ4b!s7$cO!}\$WQ!sG'!#?n&eO2S5XO3S5Y!|@-101Q5>g0188S5ZQ54Q42Q57Q5<Q4eQ4bQ4c!{0$BQ!}a%[!s4'!}2$\O9O4Q54Q26!|,%f0O2S5]!|#%Q54f0O3S5^!s3$^Q!#XQ6!#KwPQ!#K5Q4F!s[$!#J}PLQ!#Jx+KO9!#HC-R!#HC~!#HCRVp+01Up+01Tp!#YW&!#HM+Np!#YW'!#HC+I!zm3H!zm,S5_O2S5`O2S5a!#F6$5b!#H9-S5c!#3iD4z!}>$gO4Q5QQ4kO4S5d!~0,!s|$e!|^>p!#='%5fO2S5g!|L&s!#493FO2S5h!~=:u!#3Q%i!t$3JO2S5j!#4W'!ss'EO2S5k!sg't!~n$wO4O4S5l!#4gD{!t<&m!sw,OO2S5n!#378!#Iz$VO1O2S5o!#=u5MO2S5p!t53!#7_%S5qQ4~Q5R!#5?,!#Li4!tN$r!#Li&5s!#5_@!#LX-I!#LX+S5tO2S5!#A=&!#7~,!s_3Q5r!#L'&5v!uH6DO2S5w!tK?!z5%x!t9+}Q4p!#6'$S5yO4S5zft!#5h$f1Q58Q!#>54{fs!#6P%Q!#^,0;1KpB112;f1!#4F'g019OS5|O3g019oS5}!#<>$:MS5~Q5Tg01;aS60Q13Q4YO1S61Q4XQ61Q4DQ4^!s/%O2O3S62O2S63O2!uB$MQ1<f0!#6q&DO2S64O3i2<1bpB012<S65Q!t;$!w{-nQ63O2O2Q65Q5?Q1<Q64!#aF+!xD&Q53O2S66!sR&g01<IS67!sd+6g01=dS68g01>LS69Q5TQ5VQ61Q1;Q62O3O3S6:g01?8S6;Q5TQ61!s>%6!u-%Q6:Q64Q1<eO3Q!#\O$5cQ!w?$58!v{5Q!#Q-8E!#DD0!s2+!%rK,S6<!#D50O1S6=Q!#P2$6=!vu%>g01@NS6?Q69!#P3,KO1S6@!#Op+!sq$!#P36r!s<$62O4S6AQ4e!#4h85dQ!#4<:!wJ$!#4+15hQ!~o'5yO4!$T-+!#F76!#Fk36BO2S6C!zf7S6DQ5?Q!#Ek'6>O2S6E!#Ek&Q!#Ef$58O2Q6EO3dQ!#ES&Q5FQ6>!#EN&!sj$!#E33!uv$O4O2S6F!#E3&Q5L!s^%6FO3dg01A:S6G!zV$<Q5OQ!#D|F4p!}^$gO4Q5w!#D|$!#5J+!vk0f0O2S6H!#4o$6IQ4o!#7v3GO2S6J!wc1m!#7e2K!#B/$r!wQ%!sR&t!#5f+!#7RD!#:9$S6K!tH,PO2S6L!xm3!#7R-W!#xU%!#5,%!yH+5iQ4sQ5q!#71?!t,$M!#71%!#7-LJ!#7-,6N!#Dw+!#HM+!#7'36M!#7'%!ty-k!t8@!#>J0I!#F99!#;S&O4O4fuQ6Cft!{$&R!#F:0=1tpB012=!#3Q$f0O5g01BMS6O!#3T%6Dg02\@S6Pp!#@O9!#b$6!#@Y,p!#s215_!u''Q5bQ4DQ5!$:B;!#li,!#qo-Q5x!#~H-p+01Yp+01Xp+01Wf8fofnfrg01G\S6QQ!tG%VQ1KQ!&7E$Q1m!#=i+!w{/Rg01DGS6SQ11!w-$JQ2IQ1mg01HCS6!ui$V!sa-!#H#$!#>\,!t2'!s{'!sH&!t1-UO<frO4S6VQ!t=$HeS6W!u-$O1Q1mQ1n!{$/S6Xg01IJS6!uW$J!%{6$6Z!sP%p!#nC&!s]$!sA%[!s4'!wH$L!s<$O2!&<i$!&<o%6\g01J;Q1xQ1{O2S6]!$Dp$Q1xO2S6^!sh'{!#oF%!%OM$!sc'_!s/'`!sN'!s\$ag01JcS6bg01K?!t&%f1O3!#jZ$i2>2Ha!z$$>S6cQ6aQ6b!sf'|!tn-!sF$df1Q5?g01Kcg01LI!t4'O2Q6^eS6eO1S6fQ6_Q1Wg01LjS6gO1Q1CQ6gO1g01Z4S6h!yy$g01N4S6i!s3'ZRS6jg01O6S6k!s;'OaS6lQ4IQ4Ig01P`S6mg01NRS6nQ!sL&Q!sG'Q!sB$Q@S6oQ1Bg01S1S6p!xS2qg01[6S6rQ!sA%!#?=$sO4g01T^S6tO7Q!t&9Q!s}$Q6sQ!sc+21O2O4Q6tO7O7g01U>!s_,mO2S6ug01U`f0f2!#O8$Q5|!#9&$26g01VRf0f2O2Q5|!#9,$W>!t|$nf1O3O4S6vi2?4__ffpB212?i2@8__varmap!s8$@i2A5__wit!s5$A!$6z&!{H&4D!z@%4D!tx%2f0i2B7__arith!sY$Bi2C6__sat9!s6$Ci2D!s6%8!s6$D!s<'E7!s<$10!s7$Ei2F4cstr!s4$Fi2G3HK!sA%G!}1'1O2!#R=&aO2g01C\S6w!$85%!#MZ,2I!~]+1S6!zp$y!s;$!~o$S6zQ6yO3!s^,5t!#_#$6{Q5tO3Q6S!vS$B!sH%O1Q1Bf0!#rJ$!s9-!y$%Dl!s9%f1f0O3S6|O1!#Uv$!#rz%6}Q6zQ6{g01EJS6~!t$'!s%-2?!t/0!s18!sJ$!up$?!tF%F0S70!tT+FSS71Q2?!tT$2O4O2i2H1m!sc$Hi2I1n!s1$IQ6yQ5tQ!tU81]!tUE!sJ$!tU+Q!tP'Q71Q1]!tK,!tF%!tA%S72p!#r2&I!s^%!s1$O2Q6!$Ii'g01G7S73!#71&!v6%!x8%!tW9!#76+f0O1!tA&0S74!#7<36UO<OBS75!xq'Q1nQ!t9N74Q1LQ1n!#8,&nO2S76O<OB!vl&75O<Q6VQ6RQ!#8++6XQ6ZQ6\Q6]Q6`Q6cQ6dQ!#4v%BQ1WQ!#4t1MVS77!y^$O2S78Q!#4t%!#3@?g01T;S79!s1%QkS7:!s1%RNS7;!t6$5O2S7<Q6qO3S7=!#3k%!u9%>O3g01STS7?Q7=!#3{%Q6uQ6v!~{%!~o%!~f%i2J4__x!{B%J!sk$!}+,!&A/%!#5f$7@!t-$Q7@O3pB112Jf0p+01PO1!~~%!~^%!~j/!~_%!~W%!~P%O4!~47g01W]S7AQ1BQ5_O2!t>%!x+$!s;%!$%1-2Q7BO3e!sn&5bQ5aO3eObO4OBi2K3sf!t@%K!uI$;!#Q1'Q5D!v7$\DS7C!#^Q~!#^QnK!#^Q<Q!#^Q~!#^QR!#D{6!#Dq7!xg,H!#G,2G!$#n/7DO2Q!$#[4!#M2C|!#[^&Q4o!#M2%p!#HZ=!tX$!#HB,~!#Q%'!#I805qQ5g!#Lp%!#YG't!#X~-!#Lp85i!#RG,!#LR6U!#LR1!#k<&5R!#Iw+!#LR;NO2S7E!#LRSH!~5,!uq-s!sY;Q7E!#LO4Q!t5?7D!s~-!#m4&O4O4fsQ5=fr!#L5%P!#[w-g01X=S7F!#A2$Q26Q26p-0f0Q6bg01\cS7Gn0112<!#\j&i2L1e!{y$Lg01]@Q5Df0O6Q7GQ7CQ7Gf0O2i2M1H!~n$M!#9B%;!sk&1!#kL$f0!#4n%;i2N2b!#@$$NOBQ!$C~lG!$C~;!$0-,7H!$D+&!$3#~!$3#~?Q!$2U'!$Cc07HO3S7I!y%$7I!}~+!$0+:O7O3!xE%!#:4$!w}%3!s+$4!s+$5Q1!&ag,S!vK~!vKQ!#S@1!vA,!$L|+!#5a+!#S1,!$>v/T!#EK'!$@g0!s`$E!$@g/!s_&f2f1!sT$!$@k8E!sL&3!$M6$!$@o-G!#7&2F!sR&4f!sP$O!$@s%N!$@s7G!sS&5f4!sS%!$@w%1]\!tR%f6f5g01^!#@A$!vA$H!sZ&6f5O3S7Jf2O5O5!sR$O1g01^_!ue&!y&$J!ue0I!sb&7f6!ue%S7K!|X,\Q1>f7O2S7Lg01_nQ6NO1S7Mf4Q5?Q1@g01a6Q1?Q7Kg01a!&%X+!$C&$!#Va'W!#Va6W!#Va/7NQ!#V\3Q!#VW$W!sW-!#VW-W!#VW76UO<fsO4Q7N!#E9%X!#V?1X!s^$!#V7$KQ!&g|$!#V4&KO2Q!#V%1M!#V%5!#F$6!#E}0Q!#Sn%!#EsGQ7>Q6rQ6q!#E0A!tf'!vT'f0!#DUL!#kU%7MO2O;Q1MQ1=!~N$?O1S7OO1S7Pg01b4S7Q!yE'Q7M!x#+4Q4hQ7O!yE$?Q7LQ1W!sb&R!{:$3Q!#Pl+!#Pa$K!#E?$!yV%SO1S7TO1S7UO1S7VQ1]Q2IQ!s>%W!#Xy$7X!#Pw'1]Q1]Q7W!y7/Y!s3/ZQ!sT$!#Q4F6}Q7VQ7Z!#L6Q7U!sZ-!s]+K!s]+Q7@!#M^&[g01c9S7\Q7TQ7Y!s[<7[Q7\Q7SQ7W!#O{&WO2O<O<O<Q7XQ7X!s='XO2O<!|N,X!|N7X!|N1]!|N<X!sW-!|N/X!|N=tO4Q7]!|N&Y!|N2!&['$6W!xN&9O2S7^!sJ-Q7^!|p-M!|p2M!|p5O!|pJ!#Or3Q!#OcIQ7:!s+$=Q6qO3Q7?!s7'<!#OL&!z>$_O3S7`!}:B!#O<21]Q7!$dP,!#OI%!sv$a!#O<+!#N6'f?O2O1!#OFBi2O5cstr!~>%O!}~/!#OU+!#O0'!#7s&!&qI&8f7O3O3S7bO2O1!|8$!#OB&!#9e$7b!tw$!$YW%7O2!#a|$3S7ceQ7c!z7,Y!z77Y!z71d!z7<Y!sW-!z7/Y!z7=uO4Q7d!z7&Z!z72Z!z71:O2S7e!z70e!z7-N!z72N!z75P!z7fg01c]S7f!z<9!#8CD7<!z/&S7gQ2QQ4IO1Q7gO8!z?Fo!uD%!#XV$h!#gR,!z00@O2!$d=$!z2A!z%5!vJ'!y<$8O2O2S7ieQ7iQ!$Yj5!#UAS!$Y`4Q4BQ4CQ1]g02]ZS7jf:!y4$yO1S7kO!&~;+2f9!$Yi$!#V+~!#V+$P!#V+<V!#Js~!#JsRZp!#rK0p!#t8:!#V++M!#ES2L!#3F%:f9O3S7!%JD$7mO!$h-%!w;$2f9!$Vi,J!#SG5SO2S7n!$0~&7o!tN1!#LH$p!#I2&S!#V1+NO2S7pp!#uHF!#T$/M!#T$-S7q!sx,MO2S7rf}!$W6+7mO2S7s!#y&/7l!s_%t!#VB/Z!#53$u!$W>/7n!$29&7vQ2O!#vu&OOfxQ43fw!#N5%U!$,-+_!$FM$!$EeEqQ4s!#U4$!#~y+!#UX&7t!$3O5RO2S7!$3O97!$LC&Q5k!$$,'l!#Wr9j!$#-$7x!sc'pO2S7y!$8f%!$Ow'tQ5QQ5mO!$$&G~!sz&z!t~,!y-$!$P?2Q7u!uQ6QO2S7|!s{4!$'#$S7}Q5wQ6K!#Ze,7o!#ZH@7!$WK'!$&J+!sB+!$7L6HO2S7!$Pe97!$TM&Q4oQ5i!#Y~'x!$E}/7tQ53O3S80!$7J781!yE5O7Q5CQ5GQ5MQ5NQ!$-<L5iQ4o!ta%!u',!$%V;f;f:O3S82!{0$83!uu,!we,!si'7y!vU,!y]&!$M;0!xP'!}+,OO!$-W'!z1,t!wy,!ySE!{n%S8!wV-TO2S85!uQ9!}g%[O!#a'/!|$+7xQ5kQ7}O!#a'>!t,$6!#a'SN!#4%-!y''!}u5!t>+86!#a'3!$Yg9!w|5!#5A$82!$-O0!}I-O4fyf0fx!yl&V!$-N-pB!$M]37tQ5TO3Q5WQ!$Lt381Q5ZQ80!$Lo6[Q!$LY%80Q26Q!$LO+!s|$83!{\$f0O3!t<$!sA-!zF5=f<!uD%!sZ,!#mZf!#??=Q7jf>Q!#?21=!#?2~!#?2-T!#?2<Z!#?2~!#?2R^p+0!{G%\!|h$p!#?</!$4X,!#?2+Q!zi3P!xR&>f=O3S87O3O2S8!&2`'!w;$2f=!#n@H7}Q5k!#6q%x!|8?87!#5&$9!#7y5VO2S8:!||>!u>$!|i,4y!#nv'e!~o95Q!#4W%;!sm3R!#5Z+!#p9+tQ6JQ7z!#5ZG5w!t%&<!u7,WO2S8=!uu9!#5Z$^!#5Z0!s`+UO2S8>!uq4!#9%$S8?Q7~Q84!#5x?!tK$@!#5xSQ!#5x6!#8e+!#5x4@!#o}4S!t5?88!#5c,hQ7x!#5c'|Q5{f{!#5d%Y!#j$-!$Lq2!#4M9<f;!#4M,S8AQ5|O3Q76!#SR&nQ66O3S8BdS8CQ8BQ5}Q1BQ66!sD$!$3,%dAS8D!$K~%!t25?f>!|$%E!zw%Ff0O2S8G!t9$i2P1zpB012Pf1Q1nf0O!#6Q&!sy+!{Q$1nO2S8H!tn&F!{p$F!tS+Q8Df0!sJ&I!sJ$!sz&0Q1NQ8E!'>7,:!#Gl%8Jg01d^Q8EO1S8K!tE/8J!sq&L!t=%1!#]z$V!t:,1!u:%M!sF&MQ!#jm&S8N!$;&%8OQ6|!sX,2f1O2S8P!sX$S8Q!#T8%8Q!sd&3f2O3S8R!s>%g01f8!t4%f1n20!#:Z&12!s-%!#`S$!$/y%!tn&8!%1M$H!s+$I!up%!wN/Af@!#k4$!'BN@!s%~!s%:~!$P,2!s$sS8SO2S8T!$:W%S8U!{E&!s9$O3S8VQ!$'ci!#=/AB!#=/2A!#=/~!#=/-X!#=/<^!#=/~!#=/Rbp+01ap+01`p+01_p!#=9/!#UY,!#=/+U!#=/2T!{X&BfAO3S8W!#4,$X!#=/'AO2S8Y!wD$!#=2G8?Q4!#JC&!$`t9!#=2%WO2S8Z!#:?7ZO2S8[!#86=p!#:d&\!#8;'p!#=5&!#Rc2!se'6J!#:~%]!sp3VO2S8^O2S8_!#=;$!#P{+tQ4xQ8<!#=;G7!#RD%8`!u@,[O2S8a!u~9!#=;$b!#=;9Y!#<D2gQ5h!t/&b!#;L,g!#AB&S8c!#=I?!tY$d!#=ISU!#YF/8e!w7+!$0B91]Q8d!#=L3!$VD+!sZ78X!#>L/8;!#=L&p+01AQ58p!%Zy$Rp+01]!#=R-!#:}&Z!#:}%1BQ1Nf0Q8S!#;N$!#:z,]Q8!#s:-8fg01fX!{b+O!#=^'NQ8f!sg,!t0&1N!#j@+BO2S8g!sr/h!sV&!tR&!#<N$!tJ,8hg01goQ!sN$!#jm+c!#jm6c!#jm/8i!#jm;c!sW-!#jm-cO!#jm:!vd$O4Q8i!#jp%d!#jp1dO!#jN+W!#jN1W!#jN4Y!#jNCY!vS,G!#7r-S8j!vP&!su$8j!s1,!s<,!w9/IO2S8!'Ma+2!sN$!tH1f2Q6eO1!#kh&BQ1TQ6gg01hRS8lg01i>S8m!$C+$igS8n!s1%jP!sR$`!th+og01k1S8!#rh$K!$L>,8qO2O3Q!sk$Q!sF,!$LI$8r!s9'LO2S8sO3O3g01kZS8tO2!#mH&!#:]$!$EO%lFS8!#5b$!s+$!$E[$!|t$vf2!#~p&O4f!#~|'O4!#u6'!#mx9!#mK-!#nBV!$+v$6O2S8wQ7?Q!#uV+!s}_8wg01[]S8xg01ld!t8$_Q13Q1zO1O3!t136j!#pL[!$Gs+!sS@=Q8x!#x:%!y_$!$UM&O8O8!#pyBi2Q4__x!#Y;$Q!z&'o!#FX&Q1]f1!#x@$8yO3Q1pf!&eh0nQ1]f3!{r/zO2Q1pQ8z!{<6!#q|-!s+$Qf0!#=Z2]Q2@!#=N${Q2HfAfBfEO5!#r=,E!#r=4i2R!$U[%!#yr$R!#rH-!#5d,8h!#5\$!#4c'd!#4c6d!#4c0|!#4c;d!sW-!#4c-d!#4c?AO4S8}Q8|!#4f%e!#4f1e!tE%~!#4i%X!$`2$90!#4l+X!#4l4Z!$`B691!#x?4p-!$Sr$!#xB1!}q/!}V&f1Q78!}gQ!$$6F!}K%PO2S92!$$A+>!}Pg!|E%92!sr2g01mG!s]7f3O6!|1GS4__p!$>[$S!v^'!yf$!$QZ$3Q7hf3!{H:Sf0Q7GQ2Hf7fAO4!{--!$4BA!s+$;!s+%!#z}%!s4%M!s@/!s8'!$Q1,8AQ5DO3Q!#Te9Q8G!sF$!#T&9H!sc%!#So5I!s]/0Q8JQ!#SC-L!s^%1!#S81M!$Re&mkS93Q8NO1!z['4Q93Q6|O!#WQ&8P!sR$S95!#<k%95Q93Q8R!sY'g01nD!#RzC!$^o%!tX&94!wL$:!s+$0Q8U!sy$VO1!$}4%5~Q8\Q60Q!$~7'!}e'!$~<$!#D]+3S96O2S97O!$~A'=!%Ii$98Q1=Q7OQ98Q!$8o'^f0!$8n01<g01neS99Q1>Q1;g01oPS9:!s1$209S9;Q1>g020WS9<f0O1O4O3S9=O2S9>Q2Ri2T2bsn101!ug%21112T00!t''21WS9?Q1\Q1>fCO2O1S9@O2S9A!w|&<S9B!%#{1p+01UQ9!%d7$!sD%7PQ!$:l-!su%BO2S9CQ7RO3S9DO2Q7PQ1MQ!up-f0Q!tt$!tn69AO3i2U1o!tT$U!tQ&9?Q9CO1S9E!vm&98Q6HQ!t|,Q5?Q98!#H%%9EO2S9FO2Q!v^'Q!vY$Q!vT$Q9<Q9D!vP%g022`!t%$O6!wU,]Q8e!wV,f:!'C=3Q8\O2!v$'67!v7-6!%;i%8\!%&F+96O3S9GO3S9Hg0247!y\$1!s>$!{z%98g025N!tM+9H!#8_'7OQ9=!uZ$TS9IO5S9JQ9F!$46%98Q!s5$Q98!%&~+!#WA~fC!#WA2B!#WA~!#WA-Y!#WA<_!#WA~!#WARcp!#WF4!#mY1!#WF$!#WA+V!#@e2U!#WA%CfBO3S9KO3O2S9LO2Q8g!w:$MO6S9M!#TA<!s+$8;Q4l!#S#$9NQ!%$\:!tI%9K!#Ql0!#Th+!sZ'8_!#R\+nO4S9O!#{n4!#UV&!#V_+WO2O2S9P!#V\%!$]4,5SQ!#Te$S9QO4S9R!#{SB!#YR$S9S!#V$+\O2S9T!uN9!#Oy,!uM-!#YQ&8]Q5pQ8b!tO%U!#V9;!t0$V!#V9'S9W!tl:!#V<3V!#V<-!tP&S9X!#[b<]Q9V!#V<0S9Y!#Z1/!s]79LO2S9Z!#VB'!#ZR$S9[!#VE+BQ5=p+01A!#VE%^!%6lA!s%/!%`Y4!%TG&!%`T%9!%`>3S9]!s95^!%70%9^!#;d$_g026eg027QQ5D!%72+1aO1S9!%`?,!ss$!sY$a!sL&!%7P-9!%`]&96O5S9b!$3$/!yi/9UQ!x%29XQ9AQ!w$'!vN%S9cO4S9dp!%f{-!%W9,!%U~+O2S9e!vs8O7S9fQ!%6v-9_O2S9gO!%6v1=O2Q9g!%6v29_!%6v@!uZ$O4O2S9hO!%6v,!s^$9hO3dg028=Q10!t_'!tl%!#:5%^Q9GO3!#9T'9IQ9@Q!$0-$1Xg029WS9iQ1AO2Q4JQ!s1$g02:@g02:i!w;$<Q9af0!}`=!|m%<Q4x!{&&j!{$-!#4%6!#5A$DfCO3S9k!#450!~;,!sf'9P!#45%n!#45%lO4Q!$/7+!xI%S!#452X!}s%m!#45%!#4d't!~d/n!$0_D!#6M&o!#42+]O2S9p!uW9!#OH,!#6Y58`Q5eQ8]!tL%q!#42;!t0$r!#42,s!tl:!#423W!#427t!#8Z<]Q9r!#422u!#h$5!x6<!#5P$9k!#:P$v!sm+!#8=&S9!%8D&5p+01C!zV&5=Q5XO3!}-%2R!sC%_!$}l'0!$7f%9fO2S9xf0g02;YQ9xO1O;!#A,%9MQ!}o'!}P:!%E3H!%n{7!%bi4!s%2z!#5G2y!s3/!sD2O1S9{!s95|!#5z&|!#5G$}Q!%F#-!%o+-!sd$!%Ew,OQ3~!#KL$!sF&z!sF,!#K^$9yO1S9~!#Ko%9~!t0$:0O4S:1!$B5A!#>z>]Q9L!+33&5!u<$:!zb%:3!{W0!#>k&9QO4S:!|u$9cO4S:5!#6i8!#6l$:O1S:!%Fo+2S:7!#6q9!#6n0}O2S:8!#6n19eO2Q:8!#6n3}!#6n@!v=$O4O2S:9!#6n/}O1Q:9O3dQ!%FaL!#5b$6I!#50$!#4i&!#4#09qQ!~?29!%oJ%Q!#No'DO2O1S::O2S:;Q!}X'!|i'!|g%!vJ%B!vJ&_!$:c3=Q68Q69Q9Z!#Kp+:0O3O3S:<Q:3g02<kS:=Q1<Q:!#4E2Q9ZO2Q!xZ%Q:3Q6;Q9ZQ61!sh$Q67Q9L!sD%6O5!}V,!x\'!x5:!}VC4!s;=EQ!+J#$S:>!|f4:?!s95!#?%$HQ:@!{o%AQ!%Oz2M!|^/!si$!|~,!#?h-!t?$!|y-x!#Ub&!$[N$:BO4S:C!|q0:4!#?~>!|w:!#6W$!%?J$S:D!#6U&!#@Q3!#Cy&!#@K4!|X1E!|XG:AO2S:F!|X2:7O2Q:F!|X3:A!|XBC!|X+G!|X/!s^$:G!|XW!vJ:Q9v!z<$S:!%%t+O4S:I!}+3S:J!}/?6IQ!|m=E!|mI8^!|m-B!|m%KQ:DQ!|h&K!|h38^O!$a|%2Q:DQ6;Q8!yg$:B!|h$!xv-6O!%[=%g02^8Q9@!#]1/7k!zH&7k!zH%L!sy$1!%\?27j!tG&!#3U$M!sV$S:NO2S:O!#YU-!w#+!sX+9@O2!t,%2S:PO2Q68g02_LS:QQ9@!un-LO3S:RO3S:Sg02`!tz%1!s>$!%[o':SQ:P!%[o/!#Wo~fD!#Wo2C!#Wo~!#Wo-Z!#Wo<`!#Wo~!#WoRdp!#Wt4!$FO6Z!#Wo+WQ9vO!$/f&CO2S:T!vx$MO6S:U!#5U&!}&@!#5U=!$u4$!#Ep+:V!}UT!#9YK!#Cn1!s>2!#Cc-:W!#9U4X!s95Y!#9h&Y!}D%ZQ6?Q:Q!#9H%!#RP-!sd$!#9c+!sA0!%[{$3Q:LO4S:[!#9M0!vv@:V!vp&:OO2!vS2S:\O4S:!w'$C!#Bj6!#Bm$9!u@%^!uM+2S:_!w,8!#9=2ZO2S:`!#9=2EO2Q:`!#9=3Z!#9=A[!#9='a!#9=/ZO1Q:a!#9=P!s+%8cQ5S!#<>$!#LW+!#9K3!#LT1W!#Qo%EfD!%,7$S:b!#9l%c!#9l/dQ9!%=;39!%t|%6L!$6z&!$Jt1!#Pp&!tM%p!$5+$O!$Lx%!#RM+t!#PP,:e!#QvD!#TB%:f!t+%!~1$O2S:g!ul9!#yZ,!#TB59SQ5nQ8`!tL%h!vN4!#Qv&!t0$i!#Qv+:j!tl:!~P4X!~P3kQ6H!wg<:i!#Qq1:lO!$_q6!s]/:b!sU+!#Ua&S:m!#3P+DQ!{I%C!{I&`!#>#8:QQ::Q:RO3Q:Of0!#Fs':UQ!|e'!|9:Q!%oXP!}I11aO1S:nO1S:o!#3y4p!s95q!#44&q!#44$r!#Fv/!#FV/p!#44<o!#_[+4S:s!#PN;!#BO$!xT@Q:!$a1/S:!$kg&!#[#&!#M90!#4W$u!#4W8EQ!#4J+S:vO2S:w!#4MGrO2S:x!#4M2_O2Q:x!#4M3r!#4MAs!#4M'y!#4M/rO1Q:y!#4MJ!#3<-6I!#3-0!~G1:hQ!|_2:k!w'0!#C5+!#PM&E!%Pz&kO2S:!&p'$!|:'!{c%S:{!{f+w!{fF69Q:OQ9GO3S:|Q:t!#F\&!&j02!#9t$!x_-Q:tQ6;Q:O!#ug&Q67!y&16!|[0!xi&!xG:!|[4!#=T-!|L2!s%@55O1S:}!|O3!|Y/!$P^3S;0!|l&;0!|l$;1g02=I!#Pc&!&JI,!sc$!&JF+!}x$;!v6$:}O1S;3Q4^Q;2Q;3!so%4O2S;5!|v&!uz'6C!{C:S;6!{F0;1O2S;7!{F3wO2Q;7!{F3;1!{FA!tU$!{F$;8!{F/!s^$;!#YU$N!{CN!~v<zQ!#cB4!{n9!zj+!%ZR$!zi=:!#bL%:wQ5VQ;2Q1;Q;4O3O3Q6Cg02>5Q:vQ6B!wA$!%B8$BQ6BO2O5O4Q!%sv$:UQ;6!$/O$f!&Zz$!#Kl~E!#Kl1S;9!#[C$!#Ko~!#Ko&[!#Ko<a!#Ko~!#KoRep!#Kt4_p!#Kt5!#Ko+XQ:b!#Ko'DO2S;:O2fD!'$M$!zoY7jf0!#6P$;;!zyL!#7iI;;!#7J5!#7G&!~f%!{\77!wy$PQ!$>?28~Q90Q!$=G6!$4w%1TQ6gQ8l!$I#&n!s+$oQ8rO3Q8sO3Q!$Hh8!$=p&v!$=^-S;<!$=a`!$=[$4!{i+=!$H,8!skA<!%?S+;!%gy&:2O2!$Gj'!$=0B!s+$!$F3'MQ1Bf1Q7a!$eo'1Q1]f!#dB%3!$ER7!$E:$BO3!s}$!%JJH!$>9$:TQ:H!$;o';:!#3~~!{0$F!{0&>!#4%-?!#>w%!#4%~!#4%%\!#4%<b!#4%~!#4%Rfp!#4-4!$b0+!#4-,!#4%+Y!#PW2XQ1UO3O2S;@!#4A'EO2O2fE!#4>:!s+/8bQ5p!#Qs%{!#4L7f0O!#N},!#OR+!#4w6;?!#4`+7|!#4`'!$x<0!#PM&!#QS+!$bk%r!#R#/t!#P,+!$wMD!#T-$S;AQ!#QP'_O2S;B!tv9!#QP$f!#QP1!#7J&9oQ6LQ9S!s<$!#QM:!t,$C!$`dSY!#QJ0!v\1>!sp/!#8q3;C!$`l3!$$H1!wT3@!t6,!#U?'!#8H&E!#8H%D!#8H%a!#8H4g02aNfEf>O!$SJ$!&%M/;9O2Q1mQ;9!&%M%!#3s%7j!tz$9!#?a'4ZO1S;DO2Q2!&xA%!sq4?!sq&?!sq8?!sq%!si+!#4j~jfG!#4j%!&p,,S;FfF!#4j~!#4j-]!#4j<c!#4j~!#4jRgp!#4o4!$oy1!#4o$!#4j+Z!#4j2Y!#^C%GfF!#^C%;G!#4s'FO2S;HO2fF!#4vG]Q5e!{Q%!%9V:;!#r,-Q!~y,!sR8F!#4w,w!#4w'=!sZ0!#3t&!#4w+[!#4w,!#5K't!#3T+!#4wDp!~u-!vl$!~o;!#4q$g!#4q0!#7D':fQ7|Q9o!#4q?`O2S;I!#4qSZ!#4q>E!#4q@I!#4q4>!wN@G!#4q,!#8]+!#4q$F!#4q%E!#4q%b!#4q-f0!#3l1!~=%H!#M%3!&>_%;J!#4'6!s[%I!s[2!#4?2!&D%$jp+01ip+01hp!|/:!$Hl6!|9/!|$+\!|$&J!%~7,3S;Kf!'8Y,!#gz3\Q1!$5P$;LO2Q8!u%$!u6$J!#5&%!%My,!sj,xO2S;!$`#$p!%Q20!wJ'M!%oP$!&FTF!sY'L!sY%!&F_7p!%PH&mp+01lp+01kf!s7$!%P5+Gf1f0!#SI%!ud1;KO2O2S;OO2!$[w%1]Q8k!u>&P!#H,'!vF,^f0O2Q!,@4$!s7%!$fF4!w4%K!w4/O!#HY%012PQ!&;y4!y2$!%Z:'IO2O1S;Q!#|i&;QO2S;R!sR+2IQ8qO1S;SO2S;T!#Im&Q;RQ;N!%iwL;RQ;R!v5&;RO2Q;TQ;N!&::_!&9a$!tu&!&9a']O2Q;SQ1x!%k4Q8qQ1x!w~'xO2O<OB!%ix-j!$i;6j!$i;/;U!$i;;j!sW-!$i;-jO!$i;>GO4Q;U!#Qw%k!$i81kO!%bj/KO2S;V!%bj-;!&K~$!$iW$_!$wB1_!$iT4a!%bjL!$iQ4!#RJ,!#QF@9Q!$ht+<!#QO+7_O3O3Q;=!$hy%!%i{H!#QR4!&:B'8yO2f1O2Q!%i{+!#QG'!{c+QO2!$I^$e!%bz&i2V!$oK%!&F?$Vi2W!s7&7!s7$W!s='X!s=&!&Fw$X!s+$!%jF8!|\1!%jQ$!~k$1O2!%j7+!}V-;P!#5\&;OO3eQ;LfAO6Obi2Y3A16!ul$Yi2Z2SZ!s2$Z!$f-$!$f+'1012!$f5%i2[1a!t^$[Q:cf0O6!s3$MQ:Mg02bcfD!#XtR!%og<!#X3:!$wB87g!#W`C!$vp'1r!$vp,S;W!#XJ';W!%huGsQ1VQ7hQ1pf1!ss%!&QN-Jf0fKfD!%hmG!xJ'2O6O4OBOBO!sV%K!s2/!s+$!$m^A!&3w:!s+$NOBi2\3ZL!%q5$\i2]3ZL!sH%]i2^3RD!s3%^i2_3BR!s3%_!&4MmK!&4M<7JO2S;X!&4H&!&w+~!&w+~!&w+=7J!#?s$YO!'QO8;XO3S;!#UR$;Z!'QO0FQ5s!t:1!%gn1OQ5jp+!&^@9Q5uQ5ffy!%gW+!tS%!#E]$!tY$7J!tF$5oQ2LQ5vQ2O!&^p&OOftQ43!&q18!&6;Ai2`2d!sD%`i2a2b!s2%a!#3`$i2b1l!$n3$b!zq%2112P12bfgfEfAf5f1O5Q5P!z:hC!'Xa<~O2S;[!z9'J!z9~!z9T!&dF6!%m}+!&8#-!z9+A!z93@f~!%OW%!z58[O3S;\!z5%\OMf0O7f0i2c2HP!wt$ci2d3ms'!s3$dO:i2e3_H!#Xb$!xn&!#8x'1!#8x2!sF$!#4K$2!sLCi2f4DPOS!s4$f!sTEg3_H!#:U$g!sS'1!tO?3!tuH4!tGEh3_H5!s3$h!sSEi3_H!{u%i!sSEj3_H!|P%j!sSEk3_H!}'%k!sSEl3_H!}4%l!vKCi2m3_H!s3%m!t$En2_!%QK$n!sR?2!sR$o4ROO!w-%oi2p3FR!s3%p!s+$5i2q2HB!s2$qi2r2H!&S`$ri2s2fc!s2$si2t1F!s1$ti2u2t!xp%ui2v2t!w[%vi2w2t!w:%wi2x2t!vq%xi2y3s4v!s3$yi2z2a!{+%zi2{2a!so%{i2|2a!so%|i2}2a!so%}i2~2a!so%~i302a!wA$30i312a!vx$31i322a!v7$32i332t!sJ%3i342t!sJ%4i352t!sJ%5i362ra!s2$6i372d!|s$3!td%<i382d!v8$38i394fil!|~$3!#^D$8i3:4rsa!uF$3:i3;2t!sT%;i3<2g!s2%<i3=3sp!t?%=i3>2lo!s2$>!sk$!x$%9i3?3m!xA%3?i3@4s0st!s4$@i3A1!wA$3Ai3B1k!s1$Bg02@Z!#5|?!#7,6!#6:~!#6:0!#MW'Fei3C6GZPUTS!u1$Ci3D4ZRI!yq$3Di3E4ZRD!s4%Eo").
Qed.

(** Case 2 from 0x16e00, after s10's spill to the frame's probe word (the patched harness): a cell of [sz * ni]
    bytes (rounded up to 16 on the stack), zeroed (harness patch 03), the copy of the input at [S], the NUL,
    gzfwrite(cell, sz, ni, file), the cell's end, s10's reload; a zero result ends the call.  s9 saves the stack
    pointer and is reset to 79 after it. *)
Lemma c2_body : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre d2 : list Z) dp'
    (sz ni S : Z) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (z : word) (j1 : list byte),
  zrd_keep_law psegs addr zrd dblocks -> zri_keep_law psegs addr zri iblocks ->
  gzfwrite_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ d2) -> frm0 fc ->
  croom k r -> (k <= 1)%nat ->
  1 <= sz <= 16 -> 1 <= ni <= 16 -> S = dp + zlen pre -> dp' = dp + zlen pre ->
  rw_cells psegs m (bv_unsigned sp0 + -144) [C8 z; CB 16 j1] -> z = wz (bv_unsigned sp0 + -144) ->
  implM psegs
    (gbind gops (h_vla_open hops (VZero (vla_peek (sz * ni) d2)))
       (fun s => gbind gops (gzfwrite gops gfuel s sz ni r)
                   (fun x => let (f, r) := x in gbind gops (h_vla_close hops) (fun _ => gret gops (f, r =? 0)))))
    s (at_join k c s0st m00 lo sp0 gp tp rsav dp' d2)
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 a2 a3 a4 a5 a6 a7 (wz S)
             (wz dp) (wz ni) (wz sz) s11v (wz (zlen d2)) (wz (Z.of_nat k)) (wz 79) (wz (bv_unsigned sp0 + -144))
             (wz 67464) t3 t4 t5 t6)
        F (wz 0x16e7c) fc None m (seg_rom psegs)).
Proof.
  intros until j1. intros ZRDK ZRIK GZFW HW FRM ROOM HK HSZ HNI HS HD FRS ->.
  pose proof HW as (ENV0 & FACC & ENV & GZF & MOK & API & CELLS & DATA & DRNG & CLI & DPOS & DLO & DLEN & LO & AL
                    & SPB).
  pose proof LAWS as (L_mi & L_stk & L_sep & L_perm & L_own & L_push & L_pop & L_fl & L_frefl & L_ftr & L_fmono
                      & L_above & L_csep & L_cw).
  pose proof (L_stk _ _ _ _ _ _ _ ENV) as ST. pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
  pose proof (stk_lo_nonneg _ _ _ _ ST) as LO0.
  pose proof (STK FGzfwrite) as STK0.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR.
  rewrite unsigned_lit in ST by lia.
  pose proof (munch_refl [(lo, bv_unsigned sp0 + -160)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  assert (ZP : 0 <= zlen pre) by (unfold zlen; lia).
  assert (ZR : 0 <= zlen d2) by (unfold zlen; lia).
  assert (ZA : zlen (pre ++ d2) = zlen pre + zlen d2) by (unfold zlen; rewrite length_app; lia).
  pose proof DATA as SRC0. rewrite gz_bytes_app in SRC0. apply bytes_at_app in SRC0 as [_ SRC0].
  unfold gz_bytes at 1 in SRC0. rewrite length_map in SRC0. change (Z.of_nat (length pre)) with (zlen pre) in SRC0.
  rewrite <- HS in SRC0.
  assert (LD2 : Z.of_nat (length (gz_bytes d2)) = zlen d2) by (unfold gz_bytes, zlen; rewrite length_map; reflexivity).
  assert (SB : 0 < S /\ S + zlen d2 <= lo) by lia.
  clear DATA.
  set (n := sz * ni).
  assert (HN : 1 <= n <= 256) by (subst n; nia).
  destruct (al_facts n HN) as (HAL & AL16).
  set (al := Z.land (n + 15) 2032) in *.
  eapply implM_evt; [| intros ms' HP; exact HP].
  carve_frame 4096%nat ST.
  do 7 step.
  rewrite (unsigned_lit ni) by lia. rewrite (unsigned_lit sz) by lia.
  replace (ni * sz) with n by (unfold n; lia).
  rewrite (unsigned_lit (n + 15)) by lia.
  fold al. rewrite (unsigned_lit al) by lia.
  repeat match goal with |- context [bv_unsigned (Z_to_bv 64 (bv_unsigned ?x + ?k))] =>
    rewrite (unsigned_lit (bv_unsigned x + k)) by lia end.
  replace (bv_unsigned sp0 + -160 - 4096) with (bv_unsigned sp0 + -4256) by lia.
  lstep.
  step. if_cases K2; zify_cond K2.
  { exfalso. rewrite !zb_signed, !unsigned_lit in K2 by lia.
    rewrite !(proj2 (Z.ltb_lt _ _)) in K2 by lia. lia. }
  (* the copy length: min(dataLen, n - 1) *)
  set (nz := if zlen d2 <? n then zlen d2 else n - 1).
  assert (NZ : 0 <= nz <= zlen d2 /\ nz <= n - 1).
  { subst nz. destruct (Z.ltb_spec (zlen d2) n); lia. }
  set (nn := Z.to_nat nz).
  assert (NN : Z.of_nat nn = nz) by (subst nn; lia).
  set (aln := Z.to_nat al).
  assert (ALN : Z.of_nat aln = al) by (subst aln; lia).
  (* the probe piece, the cell's [n] bytes (zeroed by memset: harness patch 03) and the rest of the [al] *)
  set (nnn := Z.to_nat n).
  assert (NNN : Z.of_nat nnn = n /\ (nn <= nnn - 1)%nat /\ (nnn <= aln)%nat) by (subst nnn; lia).
  lazymatch type of FR with rw_cells _ ?mm ?A [C8 ?z; CB 4088 ?j] =>
    pose proof (rw_cells_split_CB psegs mm A [C8 z] 4088 j [] [(4088 - aln)%nat; nnn; (aln - nnn)%nat] FR
                  ltac:(cbn [sum_nat]; lia)) as FRS4
  end.
  clear FR. cbn [app mk_CB_cells] in FRS4.
  lazymatch type of FRS4 with rw_cells _ ?mm _ (?c0 :: ?c1 :: ?c2 :: ?c3 :: []) =>
    pose proof (rw_cells_app_elim mm _ [c0; c1] [c2; c3] FRS4) as [FRP FRC];
    pose proof (rw_cells_app_elim mm _ [c2] [c3] FRC) as [MZ R2];
    clear FRS4 FRC
  end.
  cbn [cells_size csize Nat.add] in MZ, R2.
  lazymatch type of MZ with rw_cells _ _ ?A _ =>
    replace A with (bv_unsigned sp0 + -160 - al) in MZ by lia end.
  lazymatch type of R2 with rw_cells _ _ ?A _ =>
    replace A with (bv_unsigned sp0 + -160 - al + Z.of_nat (nnn + 0)) in R2 by lia end.
  pose proof (bytes_at_firstn _ _ _ nn SRC0) as SRC.
  assert (LSRC : length (gz_bytes (firstn nn d2)) = nn).
  { unfold gz_bytes. rewrite length_map, length_firstn. unfold zlen in NZ. lia. }
  do 5 step.
  lazymatch type of MZ with rw_cells _ _ _ [CB _ ?j0] => call (memset_z (bv_unsigned sp0 + -160 - al) nnn j0) end.
  all: try exact MZ.
  all: try (rewrite unsigned_lit by lia; reflexivity).
  all: try reflexivity.
  all: try (rewrite unsigned_lit by lia; lia).
  all: try assumption.
  lazymatch goal with H : rw_cells _ _ _ [CB _ (repeat _ _)] |- _ => rename H into MZ0 end.
  lazymatch type of MZ0 with rw_cells _ ?mm ?A [CB _ ?zs] =>
    pose proof (rw_cells_split_CB psegs mm A [] nnn zs [] [nn; (nnn - nn)%nat] MZ0 ltac:(cbn [sum_nat]; lia))
      as MZS
  end.
  clear MZ0. cbn [app mk_CB_cells] in MZS.
  lazymatch type of MZS with rw_cells _ ?mm _ (?c0 :: ?c1 :: []) =>
    pose proof (rw_cells_app_elim mm _ [c0] [c1] MZS) as [DST Z1]; clear MZS
  end.
  cbn [cells_size csize Nat.add] in DST, Z1.
  step. step. step. if_cases K3; zify_cond K3; [| step].
  all: do 3 step.
  all: lazymatch type of DST with rw_cells _ _ _ [CB _ ?jk] =>
         call (memcpy_z (bv_unsigned sp0 + -160 - al) S nn (gz_bytes (firstn nn d2)) jk) end.
  all: try exact DST.
  all: try exact SRC.
  all: try exact LSRC.
  all: try (rewrite unsigned_lit by lia; reflexivity).
  all: try (left; unfold zlen in *; lia).
  all: try assumption.
  all: try (rewrite ?Z.mod_small in K3 by lia; rewrite NN; rewrite unsigned_lit by lia; subst nz;
            destruct (Z.ltb_spec (zlen d2) n); lia).
  (* the cell as one byte array, then the harness's NUL at [n - 1] *)
  all: lazymatch goal with H : rw_cells _ _ _ [CB _ (gz_bytes (firstn _ _))] |- _ => rename H into CPY end.
  (* the zeroed rest of the cell and the [al] bytes' tail, as one cell *)
  all: lazymatch type of Z1 with rw_cells _ ?mm ?A1 [?z1c] => lazymatch type of R2 with rw_cells _ _ ?A2 [?r2c] =>
         replace A2 with (A1 + Z.of_nat (cells_size [z1c])) in R2 by (cbn [cells_size csize Nat.add]; lia);
         pose proof (rw_cells_merge psegs mm A1 [] [z1c; r2c] []
                       (rw_cells_app_intro psegs mm A1 [z1c] [r2c] Z1 R2)) as REST
       end end.
  all: cbn [cells_bytes cbytes app cells_size csize Nat.add] in REST.
  all: clear Z1 R2.
  all: lazymatch type of REST with rw_cells _ _ _ [CB ?kk _] => replace kk with (aln - nn)%nat in REST by lia end.
  all: pose proof (rw_cells_CB_len _ _ _ _ REST) as LREST.
  all: lazymatch type of CPY with rw_cells _ ?mm ?A [?c1] => lazymatch type of REST with rw_cells _ _ _ [?c2] =>
         pose proof (u8arr_of_rw_cells psegs mm A _ _
                       (rw_cells_merge psegs mm A [] [c1; c2] [] (rw_cells_app_intro psegs mm A [c1] [c2] CPY REST))) as U
       end end.
  all: cbn [cells_bytes cbytes app] in U. all: rewrite app_nil_r in U.
  all: clear CPY REST.
  all: step.
  all: lazymatch type of U with u8arr _ ?mm ?A ?bs =>
         pose proof (u8arr_store_ok psegs mm A bs (n + -1) _ U
                       ltac:(rewrite length_app, LSRC, LREST; lia) eq_refl) as SOK end.
  all: step.
  all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mm (Z_to_bv 64 ?E) (le1 ?v)) _) =>
         change (write_to_mem mm (Z_to_bv 64 E) (le1 v)) with (write_to_mem mm (wa E) [Z_to_bv 8 (bv_unsigned v)]);
         lazymatch type of U with u8arr _ _ ?A ?bs =>
           pose proof (u8arr_write psegs mm A bs (n + -1) (Z_to_bv 8 (bv_unsigned v)) U
                         ltac:(rewrite length_app, LSRC, LREST; lia)) as U'
         end
       end.
  all: clear U.
  all: store_done.
  all: do 5 step.
  all: apply evt_done.
  (* the model learns the cell, then gzfwrite(cell, sz, ni, file) *)
  all: lazymatch goal with U' : u8arr _ ?mm ?A (upd (gz_bytes (firstn _ _) ++ ?jr) _ ?x) |- _ =>
         replace x with (Z_to_bv 8 0) in U' by (f_equal; apply unsigned_lit; lia);
         replace (Z.to_nat (n + -1)) with (Z.to_nat (n - 1)) in U' by lia;
         destruct (cell_vla_bytes_gen d2 n al nn jr ltac:(lia) ltac:(rewrite NN; reflexivity) LREST) as [VB1 VB2];
         destruct U' as [UB UW];
         pose proof (bytes_at_firstn_b _ _ _ (Z.to_nat n) UB) as UB2;
         rewrite VB1 in UB2;
         set (J := map bv_unsigned (firstn (Z.to_nat (n - 1) - nn) jr)) in *
       end.
  all: assert (D2R : Forall (fun x => 0 <= x < 256) (firstn nn d2))
         by (apply Forall_app in DRNG as [_ D2]; rewrite <- (firstn_skipn nn d2) in D2;
             apply Forall_app in D2 as [F2 _]; exact F2).
  all: eapply (VLA_OPEN _ _ _ _ _ _ (bv_unsigned sp0 + -160 - al));
         [ exact UB2
         | split; [cbv beta iota; subst J; rewrite zero_junk by (subst nnn; lia); apply vla_bytes_zeros|];
           rewrite VB2;
           apply Forall_app; split;
           [ exact D2R | apply Forall_app; split; [subst J; apply unsigned_bytes_range | repeat constructor; lia] ]
         | ].
  all: cbv beta.
  all: set (bs := vla_bytes (vla_peek n d2) J) in *.
  all: assert (BSR : Forall (fun c => 0 <= c < 256) bs)
         by (rewrite VB2; apply Forall_app; split;
             [ exact D2R | apply Forall_app; split; [subst J; apply unsigned_bytes_range | repeat constructor; lia] ]).
  all: assert (ZBS : zlen bs = sz * ni)
         by (rewrite VB2; unfold zlen; rewrite !length_app, length_firstn; cbn [length]; subst J;
             rewrite length_map, length_firstn; unfold zlen in NZ; fold n; lia).
  all: lazymatch goal with |- implM _ _ _ _ (MS _ _ _ _ _ ?mc _) =>
         pose proof (gzf_local c s m mc file r sp0 tp lo ZRDK ZRIK ENV GZF API MU WM ltac:(lia)) as GZF1 end.
  all: assert (ROOMS : gz_room r (sz * ni)).
  all: [> eapply gz_room_mono; [| exact (proj1 ROOM)]; fold n;
          assert (0 <= Z.of_nat k * 2 ^ 61) by (apply Z.mul_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia]);
          assert (2 ^ 32 = 4294967296) by reflexivity; lia | idtac
       | eapply gz_room_mono; [| exact (proj1 ROOM)]; fold n;
          assert (0 <= Z.of_nat k * 2 ^ 61) by (apply Z.mul_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia]);
          assert (2 ^ 32 = 4294967296) by reflexivity; lia | idtac ].
  all: eapply igb; [eapply (GZFW r file (bv_unsigned sp0 + -160 - al) sz ni bs ltac:(lia) ltac:(lia)
                              ltac:(fold n; lia) ZBS ROOMS API) | ].
  all: try solve [eapply L_push; [exact ENV | rewrite !unsigned_lit by lia; lia
                  | rewrite unsigned_lit by lia; apply (munch_weaken [(lo, bv_unsigned sp0 + -160)]);
                    [intros ? [Hx _]; split; [exact Hx | exact I] | assumption]
                  | assumption | assumption]].
  all: try solve [split; [exact UB2 | split; [exact BSR | split; [reflexivity | split; [reflexivity
                         | split; [reflexivity | split; [split; [exact GZF1 | reflexivity]
                                                         | split; [exact (env_wr_okf _ _ _ _ _ _ _ _ ENV)
                                                                  | split; [rewrite unsigned_lit by lia; lia
                                                                           | split; lia]]]]]]]]].
  all: try solve [rewrite unsigned_lit by lia; lia].
  all: try solve [rewrite unsigned_lit by lia; Z.div_mod_to_equations; lia].
  all: try solve [assumption].
  (* gzfwrite's return: the handle after it, the cell intact, the frame and env since the case's start *)
  all: intros [r' rr] s' ms' POST.
  all: destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F'
                         & fc' & m' & E & FRM' & ENV' & FRAME' & KEEP' & (RES' & RNG' & STEP' & API')).
  all: subst ms'. all: cbn [fst snd] in ENV', RES', RNG', STEP', API'.
  all: pose proof (gzf_after _ _ _ _ _ _ (r', rr) _ _ GZF1 RES' STEP') as GZF'. all: cbn [fst] in GZF'.
  all: destruct RES' as [A0 _]. all: subst a0'.
  all: pose proof (mode_after _ _ _ _ _ _ _ _ GZF1 GZF' STEP' MOK) as MOK'.
  all: pose proof (hroom_after _ _ _ _ _ _ _ _ _ GZF1 GZF' STEP'
                     ltac:(fold n; split; [lia | assert (2 ^ 32 = 4294967296) by reflexivity; lia]) ROOM) as HR'.
  all: pose proof (gzw_zero rr RNG') as ZG.
  all: pose proof (rw_cells_of_u8arr psegs _ _ _ (conj UB UW)) as CELL.
  all: rewrite upd_length, length_app, LSRC, LREST in CELL.
  all: replace (nn + (aln - nn))%nat with aln in CELL by lia.
  all: apply (frame_carry0 _ _ _ _ _ _ _ _ FRAME') in CELL; [| rewrite unsigned_lit by lia; lia].
  (* s10's spilled copy, for its reload *)
  all: apply (frame_carry0 _ _ _ _ _ _ _ _ FRAME') in FRS; [| rewrite unsigned_lit by lia; lia].
  all: lazymatch type of FRAME' with frame _ _ _ ?mc _ _ _ =>
         pose proof (L_fl c s m mc (wz (bv_unsigned sp0 + -160)) [] lo ltac:(rewrite unsigned_lit by lia; exact MU) WM ltac:(do 3 eexists; split; [eassumption| lia]))
           as FA end.
  all: pose proof (L_ftr _ _ _ _ _ _ _ _ _ FA (L_fmono _ _ _ _ _ (wz (bv_unsigned sp0 + -160)) _ _ _ FRAME'
                     ltac:(rewrite !unsigned_lit by lia; lia) ltac:(intros ? Hxx; exact Hxx))) as FRAMEC.
  all: assert (ENV2 : env c s' m' (owned r') (wz (bv_unsigned sp0 + -160)) tp lo).
  all: [> eapply L_pop; [exact ENV' | exact ENV | rewrite !unsigned_lit by lia; lia |];
          rewrite !unsigned_lit by lia; pose proof (stk_of_rw_cells _ _ _ _ CELL) as K1;
          cbn [cells_size csize] in K1;
          replace (bv_unsigned sp0 + -160 - al + Z.of_nat (aln + 0)) with (bv_unsigned sp0 + -160) in K1 by lia;
          exact K1 | idtac
       | eapply L_pop; [exact ENV' | exact ENV | rewrite !unsigned_lit by lia; lia |];
          rewrite !unsigned_lit by lia; pose proof (stk_of_rw_cells _ _ _ _ CELL) as K1;
          cbn [cells_size csize] in K1;
          replace (bv_unsigned sp0 + -160 - al + Z.of_nat (aln + 0)) with (bv_unsigned sp0 + -160) in K1 by lia;
          exact K1 | idtac ].
  (* the cell's end, then the join or (no item written) the exit *)
  all: replace (ret_pc (wz 93932)) with (wz 93932) by (apply bv_eq; vm_compute; reflexivity).
  all: cbv beta iota. all: apply VLA_CLOSE. all: cbv beta. all: rewrite GRET. all: apply implM_ret.
  all: subst S dp'.
  all: step. all: step. all: if_cases K; zify_cond K; cbn [snd] in K.
  all: first
         [ replace (rr =? 0) with true by (symmetry; apply Z.eqb_eq; apply (proj1 ZG); exact K);
           do 3 step; apply evt_done;
           eapply join_stop; [exact HW | exact FRAMEC | exact ENV2 | exact GZF' | exact MOK' | exact API' | exact FRM'
                             | exact HR']
         | replace (rr =? 0) with false by (symmetry; apply Z.eqb_neq; intros E0; apply K; apply (proj2 ZG); exact E0);
           do 4 step; apply evt_done;
           eapply join_gen; [exact HW | exact FRAMEC | exact ENV2 | exact GZF' | exact MOK' | exact API' | exact FRM'
                            | exact HR'] ].
Qed.

(** Case 2 from 0x16dfc: s10 (the mode cell's stack pointer) spilled to the frame's probe word, then
    [c2_body]. *)
Lemma c2_tail : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre d2 : list Z) dp'
    (sz ni S : Z) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  zrd_keep_law psegs addr zrd dblocks -> zri_keep_law psegs addr zri iblocks ->
  gzfwrite_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ d2) -> frm0 fc ->
  croom k r -> (k <= 1)%nat ->
  1 <= sz <= 16 -> 1 <= ni <= 16 -> S = dp + zlen pre -> dp' = dp + zlen pre ->
  implM psegs
    (gbind gops (h_vla_open hops (VZero (vla_peek (sz * ni) d2)))
       (fun s => gbind gops (gzfwrite gops gfuel s sz ni r)
                   (fun x => let (f, r) := x in gbind gops (h_vla_close hops) (fun _ => gret gops (f, r =? 0)))))
    s (at_join k c s0st m00 lo sp0 gp tp rsav dp' d2)
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 a2 a3 a4 a5 a6 a7 (wz S)
             (wz dp) (wz ni) (wz sz) s11v (wz (zlen d2)) (wz (Z.of_nat k)) (wz 79) (wz (bv_unsigned sp0 + -144))
             (wz 67464) t3 t4 t5 t6)
        F (wz 0x16e78) fc None m (seg_rom psegs)).
Proof.
  intros until fc. intros ZRDK ZRIK GZFW HW FRM ROOM HK HSZ HNI HS HD.
  pose proof HW as (_ & _ & ENVa & _ & _ & _ & CELLSa & _).
  destruct CELLSa as ((z0 & j1 & FR0) & _).
  pose proof LAWS as (L_mia & _).
  pose proof (L_mia _ _ _ _ _ _ _ ENVa) as MI.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LO & _).
  pose proof (stk_lo_nonneg _ _ _ _ (proj1 (proj2 LAWS) _ _ _ _ _ _ _ ENVa)) as LO0.
  pose proof (STK FGzfwrite) as STK0.
  pose proof (munch_refl [(bv_unsigned sp0 + -144, bv_unsigned sp0 + -120)] m) as MUS.
  pose proof (wmono_refl psegs m) as WMS.
  clear ENVa.
  eapply implM_evt; [| intros ms' HP; exact HP].
  lstep.
  apply evt_done.
  lazymatch goal with FR' : rw_cells psegs ?m1 (bv_unsigned sp0 + -144) [C8 ?zz; CB 16 j1] |- _ =>
    eapply (c2_body k c s0st m00 s m1 lo sp0 gp tp rsav r file dp pre d2 dp' sz ni S)
  end.
  all: first [ exact ZRDK | exact ZRIK | exact GZFW | exact FRM | exact ROOM | exact HK | exact HSZ | exact HNI
             | exact HS | exact HD
             | solve [eapply hw_spill; eassumption]
             | eassumption | reflexivity ].
Qed.

(** Case 2, gzfwrite(input, sz, nitems, file): two size bytes ((b & 15) + 1, 8 by default), a cell of
    sz * nitems bytes. *)
Lemma case2 :
  zrd_keep_law psegs addr zrd dblocks -> zri_keep_law psegs addr zri iblocks ->
  gzfwrite_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 2.
Proof.
  ltac2:(KReplay.run1z (kr_t_HarnessCase ()) [] "#38Vp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp'2p'3g02P4g001IS10p,3ptrp,2DSp,4addrp,3zrdp,7dblocksO6g02QMQ!sR-I!sR0ip,7i!sR-d8!sR$2St!t'0!s\$2Clp,4gopsp,5gfuelg002Vp,8stack_of!tT2!t-%5d_tinp,6d_toutp,5i!s7&i!s7&!t|'!tZ,p,3envp,5framep,5wr_okOFg003jS11!t[&2Stg004IS12g004lS13g005JS14Q!s%1g005oS15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g006TS1=Q12Q13Q!sP%>O1S1?O1S1@pB1000S1A!tP$Q1Ag0076S1BQ1<!s%%g007TS1CQ1<O1Q1=g0084!vp3O3O1S1DQ1B!s%'CQ1BO1!sl+!s%Mg009BQ!ut$9nS1E!uk$!uc&FO1S1GQ1<O2!uG'!ug$HO1S1Ig00:SS1JfRg00:mS1Kg00;LS1LO1O2g00;kS1MQ1Bg00<ES1NfEg00<eS1O!t3$E!s+'!t<&PO1S1Q!s2%RO2Q!sM&!sD&SO3g00=CS1T!y{@!y\%8GZ_STACK!ygu6clientfSfRfQfNfMfKfJfPfOfIfHfGg00>WS1UQ1BfFfEO3S1VOOg00?7f3O1g00@@!u23fVfKO5f2Q!uR~!uRPVfUfTfQfP!uV$SfRfLfKfJQ!uM%IfHO3S1W!uM$ASS1X!sn%fWfVfUg00AnS1Yg00BNS1Z!uC%Q1BO2O1S1[fQfOfRO7Q1X!tG'!s_$TfUfSfQQ1YQ1Z!{=%!sX%\!sR&!t1&TfSg00BnS1]!vF5!uY5fMO6g00D@S1^Q1;g00DfS1_g00ECS1`Q1;fQO2S1ag00EmS1b!~]2Q!{l%cO1S1dO1!s$%S1eO2O2S1f!uB+g00FKS1g!#5[<!#57ifTfSfLfMOB!tD%G[S1h!yh4MO4!sE%HoS1i!sE=JBS1jfSfQfNO3!s9%KVS1kQ10fSfKg00LdS1l!xh&JfIO3S1mO1!sf'N3S1n!#43&!s7$TS1og00O0S1pf0O2S1qg00ONS1rf0!~3'4Q1:!vg%sO1S1t!vl%ui201xpB0120S1vQ1m!tb$!zV,WfTQ1f!te$OjS1w!tD$mO2S1xO5Q1XQ1rQ1pfKO2!s3$oQ1_fKQ1xO2fR!s:&rQ1xg00Q6S1yQ1S!t_$E!s%-!#3u%zO1S1{O1S1|O1S1}O2S1~!s}-Q1_fR!}B-!#4^+!s%;s!t#$20O1S2!y]&!yc&22O1S23O2Q1a!t1&M!uP$NQ1a!s}$8O1S24O2Q1pO3!tO$aQ!u56FO1S25O1S26!t%$2S27O2!s$?g00QSS28!#:,%0!}1$Dg00RaS29O2S2:g00SAS2;g00TUS2<!sQ$O1!{F6!#=v$4h!#=},fNg00U_S2=g00V<S2>!#:I&g00WNS2?Q1SfJO2S2@O3O9fUg00XfS2A!#5_~!#5_LYfXfWfV!#8;%PfOg00Z;S2BQ1_fLQ!z@&!|&$KfJO3S2CO2S2DO2!sB%g00ZXS2EQ!uo,Q2@O3S2FO2O2Q2FOMg00[5S2Gg00\@S2HfIQ1^Q1;!y|$`Q1;fRO2S2IQ!#3{$!tV$HfGfFfR!sO%fMO2fEfDfCfBfAf@f?f>!si+fL!y:$5O1!t?$!sW%LO2f=!sI'!t+$J!s4&!u1%!s?%w!~Q$!s],g00]KS2KfYO1!sL,!|N26O1S2LO1S2M!{G&2S2N!uH,2IQ!#6b1!sT%O!{u,P!tA,!|c1E!s21!s%+9!|]/!s$02S2Qf<f;f:f9OOf8!u?,kQ1S!sG%Rf7g00_;S2SQ1<O1S2TfTg00_]S2UQ10O1O7O7f0!#9x%!y%$Q1[fSfQfT!#:f0ZfYfWfXfVfTQ!#:V0ZfWfVQ!#:QIPO6!xq3TO2S2V!xq&S2WfRfU!t-$Q!#9i~!#9i&WfVfOfPOB!t?$!#9d4PO4!s@$i!s@<jfVfTfQO3!s4$kQ10fVfNQ!#9P'MfLO3S2X!#9P%Q!#9K%vQ2X!#8R1ZfWQ2WfN!}3&2XO2S2Y!#8M-N!#8M-NQ2YO2fU!#8M'2YQ!#7p3U!#7p023O2Q2V!#7212VQ!#7&/2VQ!#6]B!y2/[fZfX!y6$U!y22[!yh%!y2IQ!y25UO2S2Z!y2+[fSfV!y2~!y22XfWfPfQ!y2<Q!y2<!s@'jfWfUfR!y2/WfO!y2,NfMO3S2\!y25\!y22[fXQ2[fO!y2'\O2S2]!y2/O!y2/OQ2]O2fV!y2,]!y25V!y27Z!y23Z!y22Z!y2BQ!#<b,2:Q2;Q!#<HRRQ2=!#9M/?Q1SfNO2S2^O3O9fYQ!#<4~!#<4N]f\!{e$W!#Jw%SQ!#</$P!#<//OfNO3S2_O2S2`O!#</%Q!#<&1^O3S2a!v`%aOMQ2GQ2HfM!{y3VO2S2b!#;x&UfT!#L/$fV!#;G%QO2!#Nm$fF!#<$&!#;x+P!#;x5PO2fAQ!#;m+`O!#;m0!w>$c!s;+2Kf]O1O2Q!#;A/bQ!#:z%2Q!#=<$f=OOf<Q2Rf;Q2TfXQ!#9g1!#3A%]f\fZf[fYfW!#3A1^f[fZ!#3AJT!#3A4XO2S2d!#3A'efVfY!#3A~!#3A0[fZfSfT!#3A;T!#3A;!s@'jfZfXfU!#3A-ZfR!#3A+QfPO3S2f!#3A4f!#3A1^f[Q2efR!z5'fO2S2g!#3A-R!#3A-RQ2gO2fY!#3A+g!#3A4Y!#3A6d!#3A2d!#3A1d!#3AB!xl+_f\f[!xlKU!xl5YO2S2h!xl+ifWfZ!xl~!xl2\f[fTfU!xl<U!xl<!s@'j!{z$V!xl/[fS!xl,RfQO3S2j!xl5j!xl2_f\Q2ifS!xl'jO2S2k!xl/S!xl/SQ2kO2fZ!xl,k!xl5Z!xl7h!xl3h!xl2h!xl@!#9,dV!#9,7RO2S2lO3O9f]!#9,~!#9,Oaf`f_!#59$!#HD%!#9,$T!#9,/SfRO3S2mO2S2n!#9,:lO3S2o!v`%o!#9,'Q!{w3ZO2S2p!#9,&YfXfPfOfNfZ!#8T%UO2fM!#9A%!#95%!#9,+T!#9,5TO2fE!#9,,n!#9,1!w>$q!#9,-a!#9,4p!#9,,!#OK%OOf@Q2Rf?Q2Tf\Q!#Kn6af^f]!~{KW!~{5[O2!v#,\!~u~!~u2_f^fWfX!~u<X!~u<!s@'jf^f\fY!~u/^fV!~u,UfTO3S2r!~u5r!~u2bf_!v53\O2S2s!v8'V!z,'rO2S2t!#37-V!#37-VQ2tO2f]!#37+t!#374]!#376s!#372s!#371s!#37@!w|~!w|/`f_fXfY!w|<Y!w|<!s@'jf_f]fZ!w|/_fW!w|,VfUO3S2u!w|5u!w|2cf`!w|3]O2S2v!w|'W!w|'uO2S2w!w|/W!w|/WQ2wO2f^!w|,w!w|5^!w|7v!w|3v!w|2v!w|>!#83dZ!#837VO2S2xO3O9fa!#83~!#83Oefdfcfb!~U$]f\f[!#83%X!#83/WfVO3S2yO2S2z!#83:xO3S2{!v`%{!#83'U!xz3^O2S2|!xz']f\fTfSfRf^!#7Z%Y!#_J%OfN!#8;&!#83+X!#835XO2fI!#83,z!#831!w>$}!#83-e!#834|!#83,!#K^%OOfDQ2RfCQ2Tf`!#830!~3~!~3,bfafZf[!~3<\!~3<!s@'jfbf`f]!~3/bfZ!~3,YfXO3S2~!~35~!~32ffc!x73`O2S30!x7'Z!y''~O2S31!~3/Z!~3/ZQ31O2f!#k0&rQ31!~35a!~3630!~3230!~3130!~3?!va9]!va<!s@'jfcfaf^!va/cf[!va,ZfYO3S32!va432!va2gfd!va3aO2S33!va'[!va&32O2S34!va/[!va/[Q34O2fb!va,4!va5b!va73!va33!va23!va<!#5ld^!#5l7ZO2S35O3O9fe!#5l~!#5lOifhfgfffc!}:$`f_!#5l%\!#5l/[fZO3S36O2S37!#5l935O3S38!v`$38!#5l'Y!xx3bO2S39!xx'af`!#o`%b!#5;%]!#Y>%!#op'f!#4l+f\!#5l5\O2fM!#5l+!to%!#5l,!w>$:O2S3;!#5o+i!#5o339!#5o,!#HH%OOfHQ2RfGQ2Tfd!#5o2!|s5_!|s<`!|s+ffdfa!|s/ff^!|s,]f\O3S3<!|s5<!|s2jfg!vy3dO2S3=!vy'^!|s'<O2S3>!|s/^!|s/^Q3>O2fe!|s,>!|s5e!|s7=!|s3=!|s2=!|s=!vE9a!vE+gfefb!vE/gf_!vE,^f]O3S3?!vE5?!vE2kfh!vE3eO2S3@!vE'_!vE'?O2S3A!vE/_!vE/_Q3AO2ff!vE,A!vE5f!vE7@!vE3@!vE2@!vE:!#48db!#487^O2S3BO3O9fi!#48~!#48Omflfkfjfgff!#C2$!#48%`!#48/_f^O3O2S3C!#45:BO3S3D!v]$3D!#45']!xs3fO2S3E!xs'efd!#ga%f!#3\%a!#TF%!#gq'!#{K&!tb&!#453`O2fQ!#45,C!#451!w;$FO!#B{,m!#424E!#42,!#DG%OOfLQ2RfKQ2Tfh!#422!|Q5c!|Q+jfhfe!|Q/jfb!|Q,af`O3S3G!|Q5G!|Q2nfk!v\3hO2S3H!v\'b!|Q'GO2S3I!|Q/b!|Q/bQ3IO2fi!|Q,I!|Q5i!|Q7H!|Q3H!|Q2H!|Q;!v%%kfiff!v%/kfc!v%,bfaO3S3J!v%5J!v%2ofl!v%3iO2S3K!v%'c!v%'JO2S3L!v%/c!v%/cQ3LO2fj!v%,L!v%5j!v%7K!v%3K!v%2K!v%8!#3Rdf!#3R7bO2S3MO3O9fm!#3R~!#3ROqfpfofnfkfj!#@p$!#3R%d!#3R/cfb!#3R$N!#3R:MO3S3O!v]$3O!#3R'a!xq3jO2S3P!xq'ifh!#b-%j!~y&e!#Oe%!#b>'!#r}&!tb&!#3R3dO2fU!#3R,N!#3R1b!sR,Q2Kfq!#3O4P!#3O,!#B&%OOfPQ2RfOQ2Tfl!#3O2jfmfkfh!|2/nff!|2,efdO3S3Q!|25Q!|22rfo!v?3lO2S3R!v?'f!|2'QO2S3S!|2/f!|2/fQ3SO2fm!|2,S!|25m!|27R!|23R!|22R!|29!uq+ofg!uq,ffeO3S3T!uq5T!uq2sfp!uq3mO2S3U!uq'g!uq'TO2S3V!uq/g!uq/gQ3VO2fn!uq,V!uq5n!uq7U!uq3U!uq2U!uq6!~{ej!~{8fO2S3W!~{$q!~{~!~{Quftfsfrfofn!#?[$!~{&h!~{0gff!~{%X!~{;WO3S3Y!v]$3Y!~{+e!xo3nO2S3!$/[&!t?$!#\v$n!~J&i!#Lt%!#]-'!#ls&!tb&!~{4hO2fY!~{-X!~{2fO!~{0u!~{5Z!~{-!#@p%OOfTQ2RfSQ2Tfp!~{3!{z$qfi!{z,hfgO3!{w4!sB%ifhO3S3[!|'2vfs!v:3pO2S3\!v:'j!|''[O2S3!$/t/j!|'/jQ3]O2fq!|',!$/t5q!|'7\!|'3\!|'2\!|'7!uX5jfiO3S3^!uX2wft!uX3qO2S3_!uX'k!uX'^O2S3`!uX/k!uX/kQ3`O2fr!uX,`!uX5r!uX7_!uX3_!uX2_!uX4!~[en!~[8jO2S3a!~[$u!~[~!~[Qyfxfwfv!~_$qfpfo!~[&l!~[0kfj!~[%b!~[;aO3S3c!v]$3c!~[+i!xm3rO2S3!$-u&!t?$!#Ye$r!~&&m!#KB%!#Yu'!#gC&!tb&!~[4lO2f]!~[-b!~[2jO!~[0y!~[5d!~[-!#?y%OOfXQ2RfWQ2Tft!~[3!{a1lfkO3!{^2zfw!uo3tO2S3e!uo'n!v|0mfl!v|%f!{g/n!{g/nQ3fO2fu!{g,f!{g5u!{g7e!{g3e!{g2e!{g5!uB/{fx!uB3uO2S3g!uB'o!uB0nfm!uB%h!uB/o!uB/oQ3hO2fv!uB,h!uB5v!uB7g!uB3g!uB2g!uB2!~%er!~%8nO2S3i!~%$y!~%~!~%Q}f|f{fz!~,$uftfs!~%&p!wg0ofn!wg%j!~%;iO3S3k!v]$3k!~%+m!xt3vO2S3l!xt'uft!#WV%v!}P&q!#Iq%!#Wf'!#cX&!tb&!~%4pO2fa!~%-j!~%2nO!~%0}!~%5l!~%-!#?#%OOf\Q2Rf[Q2Tfx!$'62!vY,z!uU3wO!$&d'q!v_0pfoO3O2!{E/r!{E/r!sT0qfp!w5%mO2fy!{Y,m!{Y5y!{Y6!tZ%xO2S3n!{c3n!{c2n!{c3!tn+s!tn/s!tn0rfq!tn%oO2fz!tn,o!tn5z!tn<yO2S3p!tn3p!tn2p!tn0!}Qev!}Q8rO2S3q!}Q$}!}Q~!}QPp+01Bp+01Ap+01@f~!}^$yfxfw!}Z&t!w[0sfr!w[%!yo$!}Z7qO3S3s!}Z%s!}Z+q!{'3zO2S3t!{-'yfx!#U^%!{T&fu!#HP%!#Un'!#`}&!tb&!}Z4tO2fe!}Z-rO!}Z1r!}Z0!un$!}]5t!}]-!#>%%OOf`Q2Rf_Q2Tf|!#<`2!{'$u!{'/v!vN0uft!vN%uO2f}!{',u!{'5}!{'<|O2S3!$+m23!$+m13!$+m0!t_,w!t_0vfu!t_%wO2f~!t_,!$-D5~!t_<}O2S3x!t_3x!t_2x!t_-!|bez!|b8vO2S3yO3O9!x@$!|e~!|eTFp+01Ep+01Dp+01C!|o'}f|f{!|k&x!wb0wfv!wb%!$-M:3yO3S3!$-M$3!$-M+u!|k3~O2S3!$-M'}f|!#SN%~!|:&y!#F`%!#S^'!#^>&!tb&!|k4xO2fi!|k-!$-M2v!|k4F!|k5!$-M-!#<k%OOfdQ2RfcQ2Tp+01A!|n3!{$$y!vD0xfwO3O2O2!sW$!{$+!sI/yfxO!zl$!{92!#5D$!{<:!su&S3}!{?3}!{?2}!{?/!tL5zfy!tL<C!tL?BO2S3~!tL3~!tL2~!tL+!|ce~!|c8zO2S40!|c'F!|c~!|cTJp+01Ip+01Hp+01G!|m1!#:h,!|o&|!w`0{fz!|o$41!|o:40O3S4!v{%42!|o+y!|o2!t?$O2S4!$/M&!tK,!#Qk$!sG$!|J&}!#EZ%!#Q~'!#\>&!tn&!|{4|O2fm!|{,41!|{2z!|{4J!|{443!|{-!#<4%OOfhQ2Rfg!|{&E!#:k5!vK-|f{!{,<F!{,?EO2S44!{,244!{,144!{,+g00a2!{/a!wF$!{28}O2S45O3O9S46p+01I!{5~!{5TMp+01Lp+01!x6%p!{:'!#932!{5%p!{@$!wk/~f}!{8%!$1b:45O3S4!$1b$48OMS49!#3=1!v5'49O6!{V&|!{V6FO2S4:!{V-!tl%!#D^$!sG$!s[%p!#6E$!#Z[%!{_+!sx+!u:&!{\3!s=$O2fp!{_-!$2=2}!{_4M!{_5:!{_-!#:~%OO!#{]+!%&/:!$xG'!$xb&25O1S4;O1S4<O1O1S4=!$yC%4>O1S4?O1S4@O1S4A!$xi,4Bfj!|m&H!|m,!wT%!%6I~!%6INp!z75!#6K+!z2,!#6i+!#6Z,!z5%!ws$f0O3OO!#h@$!sV+B!#hF'!sU$f1!#hI&!#]1/!sP$f2!#]4$o!y'&D!{?/!tE$f3!#>#+KO2!#4O1!sZ$f4!#4R'g00bDS4C!{=$8!#3VdH!#3V75O2S4D!#;b&O!#3S~!#3SRSp+01Rp+01Qp+01Pp!#3g9I!#3S+F!vo3Ef5!#3V$E!#3V:DO3S4!%,@$4FOM!#3:&p!#;8+!#3=/LO2S4G!#3=%S4H!tY1!#=G,!sS$!~j,GO2S4I!#GU&!#QJ'!#3L-F!#3L-S4J!sc,FO2S4Kfv!#3R,E!#3R15!#3R3!%'A$4L!#3U0G!#3U%S4MQ2Q!#4~&OOfqQ4Bfp!~J&N!#<9,3i214DLENpB1121i223DLO!s3$2i234DRNG!s4$3i244DATA!s4$4i252HW!s2$5f}!#33~!#33R!#:?;!#BX+!#Bq+!#Bb-!#:B%Q1Y!yS$!#360!sY$A!#36/@!sP-!#3<8A!sH-!#3B,C!{-3B!sN-!#3H%J!#3H7C!sO/!#3N%2eR!#3K3g00ddS4N!#3PC!#36+:g02T>S4O!sZ/4hopsg02UVS4Pg02VnS4Qg02faS4R!{7$7O1S4SQ4SO2!tj+2O1O3!}:,!tTGZQ1DQ1BO2S4T!tZ%g>S4U!#5`E!#J:%0Q!tT$!xG$O:Q4T!sz+!sj'Q2:O2f0!t^Gg01P@S4V!tX%Zg!v14O2Q4Vg00g@!uRE!wT$hKS4WQ1DQ29f2g01dAS4Xf1Q1pO2O4O7pB0000O9i262x0i271fi281rn2001126000120127128!%Ce%4YO9i291s!s6$9S4Z!#84$N!#84~!#84R!#8/1Op!#8/5!wz$!#84+E!#;}3!{[/S4[O2S4!$Om'!z1'S4]!z@-MS4^!#8:-B!#8:5KO2S4!#|0&S4`!t_1!#b@&!sP$Q4K!#8$0!#kc&!u%,!#8&-a!#8&+EO2S4bfu!#8&,!u6$!$Zi&4]O2S4d!#8%/R!uF%e!#8%0_!#8%'fQ2Q!#F#&OOS4gfpQ4Bfo!#8+%M!#8++S4hQ2Gg00l?S4iQ1<Q!s+@g00ll!%=X$4jg00mYS4kQ1<fqO2Q4jO4Q!s5%xO2S4l!s8/~O2S4m!sr'j!s<%Q4d!s^&S4n!sQ'!w+$O2S4o!tN1!sZ+b!t:1|O2S4p!sL32Q!t$+qO4!t&/BO2S4r!uX7!sb&fv!sa+s!tB'!xy$t!t34N!sP+u!t1/AO2S4v!u592J!sZ+w!t>&zO2S4x!tT3s!sN+yO4!u9$2T!wd=!s\'w!s\+z!t^,!u4${!vg4e!sR&!u1/IO2S4|!u19!zO&SO2S4}!t6+~!tH&{O2S50!t^3t!sN'51!t7,Q4`O2!u<>Q4a!xR1}O2S52!sL4f!u76@O2S53!s}:c!s}1yO2S54!u%3r!u%+5!w?%O4S56!$;f+!#N1'EQ!#MB+S57O2S58!|s859g02hOQ1MQ1=!|M%5:g02hjQ4hO1Q2TO3Q1Mg02j0S5;g015<S5<O1g02k8Q10Q4hO2S5=g0144S5>Q5<Q59O2S5?O3g00nhS5@Q5:Q2TO2g019oS5AQ5;Q!sk&l4!t\'g02mHQ10g02n[!uH-6O1S5BO2S5Cg01@NS5Dg01>LS5Eg00iKS5FQ1G!sQ$dO1S5Gg00inS5H!s<'!%J]-EQ!%T,+S5IO1S5JO1O2O3Q!sm&pQ!s`&tO2O3S5K!s?$3!sd$PO1S5LO1S5MQ4SQ5HQ!s/$!sO%NO4S5Og02:@S5PQ!#51-O5O3!w@$O3O2!us'Q1M!s1'f0Q!vX%2G!|V=!s+$55Q54!y?%53Q!#4I${!yi4t!sH&2Q!#3i2CO2S5Q!sW1!}E&Q4IO2Q!#35$!#43'wQ50Q!|/%O4S5R!~HC!#6X$S5S!tA,LO2S5T!{W4L!|0+S5UQ!#6Q+~Q!#613fu!{^+V!}a/HO2S5W!tX:!sI%!#5%&Q!#805M!}Z-!#5i9!#L6,!#Nx,!#Fp0!t0+xQ!#5f$S5X!s,%YfqQ58!#L%72S5ZO3i2:1mpB012:Q5AQ1<g01:MS5[g016CS5\g01;aS5]Q5MQ5NO2S5^O2S5_!tj$!yU+!yS3!wm5!w$0!vz10O2S5`!v}&aQ4pQ!w'&5WQ!u?'bfqg016hS5cQ1;Q4BQ5CO3!uO9Q!uO%;1b!uO$;!uO%!#@R,pQ5^O2O2S5d!u=;5b!vX>!t/$!t&'@!sc,?!#Q-+!#A`%!s5'pO2S5eO2S5f!tJ+gg01<IS5h!t_'S5iO6g01=dS5jQ5EQ!wD$7MS5kQ5MQ1;Q5NO3O3S5lg01?8S5mQ5\!w_&3S5nO6Q5=g02oBQ10Q!#@h;Q5FQ1HQ1O!#^E,!%X+,5JO!%Wm1S5oQ5HQ1HQ5o!#3p$pQ5OQ5BQ5@Q1=Q1IO1S5q!x=$IQ5!uc$rO2!vw$qg00oBS5s!ta$BO2Q5rO3dS5tQ5@Q29g00hkS5uO2S5vQ1M!s9$10DS5wQ5pO1Q5u!sU$x!t:'Zg011DS5y!#L_$5zO1S5{Q4kQ5zQ4WQ!s?$!tm%O4O2S5|!tX&{g0120S5}!s~&|!s~$~O>O6O4g00cNS60!#\?4!#OmPQ!#Oh5Q4PQ4Q!w6$:O1S61!#OQ0S62Q!#KD+4^O6Q56fpQ!#;v6!x%:4!x84!sA/!#cx6!s%+4;O1S63!xW&64!xd-65!xw3!s$3S66!y/&66!y/$67g00jaS68g00kM!#:p&OQ26O1S69!#:x&OQ!t'$!#;;6OQ!tS$!sA'3Q1QO1S6:!#?B0<O1S6;!tR%!s2$=Q5HQ6:Q6=!tW%>O4S6?Q5B!~+$6fpQ29!#Hs$n;S6@Q1;Q4dQ5eO3S6A!#@L3!vT2EQ6<!ul/B!s1,CO2S6D!sg7EQ4@O1S6E!sS,FO2S6Gn010!s#$20000S6H!#AN6Q5@Q!|a+67O2S6I!|a'Q!|\%58O2Q6IO3dS6JQ!|L'Q5wQ67!|G+6K!sp$!|/4!v:$!|/$6L!|/'Q5}!sa%6L!sa$Mg012aS6NQ1<!#5q,Yfqf0!#5p8i2<1ypB012<!w6%Q!w1,\O3Q!#7d$58Q5kQ6:Q1;Q6>O3O3S6O!sB-CO3S6P!vE-101Q6Hg0188S6QQ6AQ57Q6CQ6FQ5B!xd$>!~}$BQ!wV%R!s4'!w7$SO9O4Q6A!v;$@Q29f0O2S6T!vN&6Af0O3S6U!s3$UQ!#g|6!~cR62!#Z^O4T!t2$!#ZNXLO:Q4YO9!#Wn$!#3M$R!#Wk~!#WkRVp+01Up+01!yF$!u'$!#Wu+Np!#i0'!#Wk+I!#A#2H!#A#+S6VO2S6WO2S6X!#UX$6Y!#Wa+O6S6Z!#FDEVQ4p!#Ez%QQ!#Sg0NO2S6[!#Bm=p!#Or%6\O2S6]!#B[%v!#Fi%S6^!sr,!z?$_!tU7jQ4x!#A&$6`!t'3JO2S6aO2S6bQ4uO4S6c!sy,EO2S6d!sm'wQ4mQ4zO!#RdF50!t?&e!st,OO2S6f!u]8!#YG%VO1O2S6g!#P^5MO2S6h!sc'~Q53Q5SO4S6i!#GI'!#AF0!t@+j!#\$&6k!#RL@!sf'!y,&!#[o&S6lO2S6m!#Fy'r!s_;Q6j!#[B&6n!u:6DO2S6o!tK?!z&%p!t9'52Q4s!#KU%6qO4S6rft!#5D$f1Q6DQ!#804sfs!#6+%Q!#mS0=1KpB112=f1!#4<'g019OS6tO3!#F7%!#H;'1<f0Q4}!#ER&S6u!sH'dQ6uQ5@!u3$}O2Q5gQ5iO6Q5lQ5nO6S6v!sf%Q5lQ4}Q1<eO3S6wQ!#A#$6ZQ!u:$6D!tv5!#D[A1EQ5IO1S6xO!#>Z3y!#>Z&y!#=%$zQ5DQ5E!#>S+1EQ1cO1S6{O1S6|!#>@,x!#>@&KQ5NO4S6}!#=`%!wm/6^Q!|i+6cQ!{z,~!{z'S6~!{}'!wp$70!$`Y+!#?4,!#=f,71O2S72!wv7!#=$0zO2S73!#=$16DO2Q73O3d!#<}0z!#<}&!#<z9}!#<z&74!#<z/zO1Q74O3dg01A:S75!xw$<!#TYJ4s!zk$jO4Q6o!#5;$!~I,!{P'6b!|P,!#4n$76!|+,GO2S77!w=1e!#4]2KO2S78!#Ti%S79!w],5a!~r'!#4ME!#77%S7:!tN,PO2S7;!sJ-!#4M3W!~m$7<!~9,!#7b+~!#S],j!#W]&S7=!~`,!#4N5!tA$>!#4N&7?!#4NLJ!#4N,7@O2S7A!#3;'Q!s_;Q7>!#4N&7B!u;-d!t>@!#;e0I!#Uf9!#8h+S7CO4fuQ72ft!{A&R!#C?0>1tpB012>!#3&$f0O5!~},!|G$!{}7!~}4!#K,-!#KK1!s%D!#Q8'L!}B%D!}K'E!#3c2!s$,S7F!s95G!#4$%7GO2O3S7Hg02=IS7I!#K45!sf$!#K4+6{O1S7!x8$7EO1S7KQ5HQ7JQ7K!sr%LO2S7M!#4=%!#3W74!v&4!#3l$;!tq/NO1S7O!s8/!z6$Q!#4$6S7R!#4'/7HO2S7S!#4'172O2Q7S!#4'27H!#4'@!uB$!#4'$T!#4'-!s^$7TO3dQ!#Iw1!zV/76Q!~}+!~W%6i!~I'!z1%f0!z09!#JD%!#Il$72Q5kQ7J!s2$LO3O3Q7Qg02>5S7UQ71Q7P!wJ$L!#IO%!vK%VO5O4g01BMS7W!zh'Rg030SS7Xp!#ER9!#vS6!#E\,p!$/f16V!|k'Q6Y!#HE$Q6lp!$Ns9!$%H,!$-N+Q6p!$;%-p+01Yp+01!tq$Wf8fofnfrg01G\S7YQ!tH%VQ1KQ!&KR$Q1o!#Bj+!#3j-Zg01DGS7[Q11!~o$JQ2KQ1og01HCS7\!sn%!sa,!v[%!#C],!t2'!s{'!sH&!t1-]O<frO4S7^Q!t=$HeS7_!u-$O1Q1oQ1p!#7-0`g01IJS7ap!#5g$RO2S7b!sP%p!$&x&!s]$!sA%c!s4'!wI$L!s<$O2!&Pv$!&P|%7dg01J;S7eQ1SQ1}O2S7f!$YE$Q1SO2S7g!sk'}!$'~%pQ1~!sl'S7h!s/'i!sN'!s\$jg01JcS7kg01K?S7l!t,%f1O3!$#7$i2?2Ha!zg$?S7mQ7jQ7k!si'~!tt-!sF$nf1Q5@g01Kcg01LI!t7'O2Q7geS7oO1S7pQ7hQ1Yg01LjS7qO1Q1CQ7qO1g01Z4S7r!z$$g01N4S7s!s3'ZRS7tg01O6S7u!s;'OaS7vQ4VQ4Vg01P`S7wg01NRS7xQ!sL&Q!sG'Q!sB$Q@S7yQ1Bg01S1S7z!xY2{g01[6S7|Q!sA%4!vD$}!|q$T^S7~O7Q!t&9Q!s}$Q7}Q!sc+24O2O4Q7~O7O7g01U>!s_,wO2S80g01U`f0f2!#TC$Q6t!#4,$29g01VRf0f2O2Q6t!#A5$W>!t|$pf1O3O4S81i2@4__ffpB212@i2A8__varmap!s8$Ai2B5__wit!s5$B!$K\&!{N&!$0@$oQ4S!tx%2f0i2C7__arith!sY$Ci2D6__sat9!s6$Di2E!s6%8!s6$E!s<%S82i2F7!s?$10!s:$Fi2G4cstr!s4$Gi2H3HK!sA%HS83Q83!#WF&XO2g01C\S84Q!$Lm$!#Rb,2K!~a+1S85O2S86!s;$!~s$S87Q86O3!s^,6l!#h7$88Q6lO3Q7[!vQ$B!sH%O1Q1Bf0!$-}$!s9-!x~%Dl!s9%f1f0O3S89O1!#7G$!$/U%8:Q87Q88g01EJS8;!t$'!s%-2B!t/0!s182!sS'!uv$g01F0S8<!tT+FSS8=Q2!tT%2O4!#8t%:i2I1n!s1$IS8>Q86Q6lQ!tS81_!tSE!sJ$!tS+Q!tN'Q8=Q1_!tI3!tD'?p!$-Z&I!s^%!s1$O2Q85!yk'g01G7S8@!#73&!v4%K!wy$!tW9!#78+f0O1!tA&0S8A!#7>37]O<OBS8B!xo'Q1pQ!t9N8AQ1LQ1p!#8/&!y>$CO<S8DOB!vo'BO<Q7^Q7ZQ!#81+7`Q7bQ7dQ7fQ7iQ7mQ7nQ!#4u%BQ1YQ!#4s1MVS8E!y_$O2S8FQ!#4s%!#3??g01T;S8G!s1%QkS8H!s1%RNS8I!t6$!{d$JQ7{O3S8K!#3j%!u<%LO3g01STS8MQ8K!#3z%Q80Q81!~z%!~n%!~e%i2J4__x!{C%J!sk$!},,!&U6%!#5e$8N!t-$Q8NO3pB112Jf0p+01PO!s}%C!~]%!~i/!~[%!~S%!~L%O!~58g01W]S8OQ1BQ6VO2!t>%PQ2KQ!s;%!#m6,S8QO2Q8PO3e!sq&6YQ6XO3eObO4OBOBi2K3sf!tQ%K!uN$=!#D+%6AQ5u!v<$\DS8R!#c`~!#c`vK!#c`5Q!#c`~!#c`R!#E/6!#D}7!xm,H!#Ny2G!$<M/8SO2Q!$<:0!$<7$!#S=;!s+$51!#`j&Q4r!#U?%h!#PN=!tX$!#P6+53!$'+&!#Q+17=Q6]!$&o$!#^a+w!#^@-!#U%86`!#T3,!#Tc6U!{C$!#RK'5TQ6~!#TA=NO2S8T!#TA%!#T>LH!~,,!#Rs,v!sY;Q8T!#T8%!th-Q!t5?8S!s~-!$$E&O4O4fsQ6Gfr!#Lf%P!#a'-g01X=S8!#n+$tQ29Q29p-0f0Q7kg01\cS8Vn0112;!#av&i2L1e!{k$Lg01]@S8WQ5uf0O6Q8VQ8RQ8Vf0O2S8Xi2M1H!~g$M!#9C%=!sq&1!#pT$f0!#4l%=i2N2b!#?z$NOBO6Q!$X[lG!$X[6!$DZ,8Y!$Xa&!$GS~!$GS~BQ!$G%'!$X@08YO3S8Z!y+$8Z!}s$4hO3!x+%!#9k$!w^%!#fA$4!s+$5!~o$!sh&!$a4~!$a4W!v0<!$Tu+!#5E+!$h^,!$J`/UQ1Bf2f0O3!$U-0!s`$F!$U-/!s_&f3f1!sT$!$U28F!sL&4!$aP$!$U6-!#6a6!sR$5f!sP$O!$U:%OO!$U:6H!sS&6f4!sS%!$o:$!|+mL!|+9!tC$7f5O3S8[O2S8\!|3'S!|3~!|3TWp!#YL4!#YB7!#;9+J!#c448[!#;4$]O!$ao88\O3S8^!|U%^!$ao0GQ7?!t:1!#Y~1PQ78p!#Z-=Q7AQ6afz!$O{+!tV%!#e/,8[!#Te$<Q2NQ7BQ2Q!$Q/&OOfuQ4B!#]i7!#DU$1!$`L$!$`D$!$`<$!$`6%0!~5~!~5T!wv2!#5:+!$lM+!#@O+!w$-!x5,C!zs&!$4=+!~;2!sf$E!~;0!~i+!sZ0!~A9!~g+!sR0!~G-G!yo3!~s+!sX0!~M&N!~M8!~z+!sY1!$`k%1]\S8!#P<$vf6!sI'g01^;S8`!s>%p!#3;-!$$5,8af2O5O5!sa$!s[%_S8b!v:&Rp!|$%!v:-I!~c'!v:1S8c!#Ol'1^Q1>f7O2S8dg01_nS8eQ7@O1S8ff4Q5@Q1@g01a6S8gQ1?Q8cg01aTS8!%[w+1S8i!uX$!#bG'W!#bG6W!#bG/8jQ!#bB3Q!#b=$W!sW-!#b=-W!#b=77]O<fsO4Q8j!#Pr%X!#a}1X!s^$!#au$KQ!'/o$!#ar&KO2Q!#ag1M!#ag5!#Qa6!#Q^0Q!#_N%!#QTGQ8LQ7|Q7{!#PiA!tf'!vT'f0!#P6:S8k!#P94!v\$<Q8fO2O;Q!$R+%CQ1?O1S8lO1S8mg01b4S8n!yZ'Q8f!x&+4Q4kQ8!ye%?Q8d!y[$!sb$!%Hv$3Q6vQ!#~0'!$@1y4RQ1_g02]ZS8pf9!v&${O1S8qO2!v7,!$h}b!#PcV1_Q8pf:Q!tX4p+01O!#Pw5U!#<d~!#<dR!#mD,p!#<n&!#o27!#<d+L!#5@2K!#3e%9!#4R-!%H/$8s!#Q+5S8t!#<`%I!#NP5RO2S8u!#{k&8v!tV1!#9:+F!sS$!#Q++MO2S8wp!#pGC!#O-/!&~A/S8x!su,LO2S8yf|!#=b,sO2S8z!#=e0r!s_%{!#Q:/Y!#51$|!$fg/8u!#|{&8}Q2Q!$hB&OOfwQ4Bfv!#>5%T!#{F+!$L9&!#TSDSQ53!$&l%_!#P^28{O!$3a4QO2S8~!#Q788yO!$'a,!$Xr%|!#Rx8!$+3%S90!sc'wO2S91Q!$e00HO2S9!#Sc'wQ4rQ6`O!$'@Gm!t/&3!st,RO2S9!$a62Q8|!u^,!$'^+~Q5QQ6e!ut,Q8v!#U=@8x!uu+d!sB4}!t2-7!sf:z!#Uf,!$+?$O4O4S95fwQ58!xW5O7Q5tQ5xQ5~Q!$0VR7=Q4v!t<%!t^,!$'W;f:!}X-96!zK$97!uI,!vs,!so'91!v%,!xx&!$:/0!w^'!|G,NO2S9!$1%&!yO-w!wP,O4S99!$>PB!{7%S9!$1%,SO2S9!$1%?Z!}0$9!$1%+S9=Q!{O+5aQ6oQ7:O!$0s>!t3$!$0s'9?O2S9@!tr9!si1p!#>s$!#3V,9!$0s'!}M5!tG+9!$0s'9!$0s,92!t;@!#7#0LQ96!$0n1!|o'S9CO4O4fxQ58fw!z9&U!$%d3!$0i48tQ!zp<Q67Q!$Qx'!sL$!$Mh-8{!$Qs$9D!$?Y79E!{i86JQ6KQ6M!$+A8!yE5!xF/4~!xF-9@Q!uj'f0!ui><!u'4\O3Q6OQ!$OF39EQ6QQ9D!$OA56RQ!$O'%9DQ29Q!$Ny+!s|$97!v%$f0O3!t<$!sA-!}S5<!}S/F!y$%G!sf,!#k%e!#B=AQ8pf=!#@V1S9H!#B3~!#B3@>!t[4I!#B6%S!#B65Y!#B6~!#B6R]p+01\p+01[p+01Zp!#X09S!#B6+P!~53O!y/&=!y//JO3O2S9K!#B669L!#9$E:Q6o!#3'%o!#3d>9JO!#h~/!#7+'UO2S9M!#4M=p!$@9%9NO2S9O!t;%9!$p~'!#mV2!sh+r!#8@%P!ss3Q!{s%Q!#9I$!$p>+wQ6_Q93!#9I&!$q7B5Q!t/&!$q7,VO2S9T!u~9!#9I$]O1!u}8TO2S9U!s`'~Q77Q9:!tW%V!#9S;!t=$W!#n,'S9X!v&:!#9P3P!#n05S9Y!#<O,!#9P4W!#n30S9ZO!$ui7!s]-9K!#9;+6dQ90O4S9[!w$'\f{Q6sfz!#6S%X!#]93!$P<,!#5<9;!#W&,2O2!#8y%]Q6tO3Q!#y@h!#5=E<Q!#PG~!#PGH9H!#4{%R!#4{5X!#4{~!#4{R!#4v1Yp!$@N:!#4{+O!#4{2NQ9F!#4i$^O!#z#V6e!}v'!{Y69G!#Ap,U!{F>p!$[+%9_!{K'77!#4F&5T!}B:!#H/$S9`Q9O!#FT%!|R+w!|4'O!#L:;9PQ!#6,+!#3h6\!#3h0!#F`+~!#56+!#3X;UO2S9a!#z_SO!#<D-bO2S9!%03'92!s_;Q9a!#ze34!$]7?9^!#3U,!#C%&O4O4fzQ6Dfy!#3O%W!#3O-Q!#z`$5u!#z`-8VQ7k!#z[0!#zV$Q8WQ6t!#zQ'X!#zB$S9d!#zE&!#4>%9]Q5u!$]O+[Q9_Q!$~z%FQ5!#I-'!%-6%!#6j+3S9eO2S9fO2!uM$MQ5:Q1=Q8lQ5:Q!#^p'Xf0!#^o01<g01neS9gQ1>Q1;g01oPS9h!s1$209S9iQ1>g020WS9jf0O1O4O3S9kO2S9lQ2Ti2O2bsn1011!ue$21112O0!#So%g021WS9!&+c$>f=O2O1S9nO2S9o!$_l'9p!%#G1!xh%9!&BO$!sD%8mQ!#`m-!su%<O2S9qQ8oO3S9rO2S9sQ8m!us2f0Q!tw$!tq5S9tQ9oO3i2P1o!tZ$P!tW&9mQ9qO1S9u!vk,5`Q!u&,Q!%5#$!~5&uO2S9vO2Q!vd'Q!v_$Q!vZ$Q9jQ9r!vV%g022`S9w!t+$O6!w^,WQ9c!w_,f4!'1D3Q!~i$!v1&5h!v@-6!$Oh%9_Q!%$u'9eO3S9xO3S9yg0247S9z!sG$M!sA$O6!uJ%g025NS9{!tS,y!#i#'8lQ9k!uc$OS9|O5S9}Q9v!$6C%5:Q!s5$Q5:eO3!#NI%9LQ!#<h$G!#<h4!$|e<!$Wb1!$}$4E!$Wt&9~O!$WN2:0!s951!$Wa%:!{}%:2g026eS:3g027QS:4Q5u!$dp,cO1S:5!$Wt+!sy$!s_$6!$|k,MO1S:7!sL,!tZ$2O3Q9eO5S:8!#^>/!#Ch-9VQ!#As19YQ9oQ!#@r&!#@C&f!#`%&1!$e,-!$ZU+2S:9!#@_6S::!$X$/:2O2S:;O!$e,1GO2Q:;O3dS:<!$X'/:2!${/':=!$X-8!uT$O4O2S:>O!$X-,!sa$:>!sa$?g028=S:@Q10!tk'!tx%!z[&NQ9xO3!yt+9|Q9nQ!#SG$1Zg029WS:AQ1AO2S:BQ4WQ!s4$Q5Pg02:iS:C!w?$<Q:6f0!#936!w#/0Q6d!#<q%{!#8r9!#Cp,>!#K},:D!#9+09!#;o1jQ9!#=s,!#JF%!$u?0!#I+&!#=_+RO!wZ$E!$8U%!#Ju'w!#HZ+O4S:F!#J5A!#L}%S:G!t/%!}h$O2S:H!uZ9!#=K$^!#=K1!#=x'~Q92Q9!#Ys$:I!#=N;!t0$J!#J$+:K!tl9!#=Q4Q!#J$6:L!#O5<_Q:J!#J$1:M!#A#5!x9<p+01PQ:DO3O2S:N!#=i,!#@,$S:O!#=n%5f|!zW&6G!%%d$:Pf{Q2TO5p+01Y!$L+'!%Bs&::O2S:Qf0g02;YS:RQ:QO1O!%:x%g02^8S:SQ9n!#=C/8q!#=>%8q!#3Y$TO2S:U!#=9'1<f0!u=&8p!#86&!#;r&>O2O1S:VO2!se%2S:W!#9u-!ux+!sa,n!sR-XO2Q5jg02_LS:Y!th$!#8l&:TO3S:ZO3S:[g02`8S:\!sG$M!sA$!#8l$1<Q:[Q:X!$uA$!#v4~QQ4RQ9I!#Z^~!#Z^@?!#Z^2:]!#La%T!#La5Z!#La~!#LaR^p!#Zc4!#u}1!#Lk$!#La+QQ:N!#LI6!|l%!#45-:IQ!~M2:L!}2&!zU$!}T'!|e'f|Q:9!|U$!|S$!#>:AE!#>:9!$oi1!s++{!#={-^!#>64_!s95`!#>I&`!}5%aQ5DQ:Y!#=n%!#>4/_!#=f%!sA6!#6A$3Q:TO4S:b!#>%/!vMKW!vM9!#>12!v+'4?O1S:cO1S:!+,I'O2S:e!v|5!$|E1:aO2S:fO2S:g!#>A/:9O2Q:fO3dS:h!#>A0a!#>A+i!#>A9b!#>A'j!#>A/aO1Q:j!sa$k!#rtS93Q6_!#7H$5T!#8+Cf?!#=?-l!#=?/S:mQ!#;N+!so':E!#9<%nQ4!#xq'!$}V1!#<<&!#=E+S!#6>$o!$|z$:p!#=w,w!#;z-qO4S:r!#=KB!#?o$S:s!#=K+XO2S:t!uf9!#=K$_!#=K1!t1+~Q4|Q9P!tO%u!#=K;!t0$v!#=K,w!tl9!#=K4R!#=K7xQ5`!s\;Q:v!#=K2y!$SDB!#=K2QQ:!&]P$:zO2S:{!#XC,9:O4S:|!|@&}Q:ef|!{i&Z!#r}6jQ:YQ:VQ:ZO3Q:Wf0O5!#SR+5\!#SR0!%Z]&!xb$3S:}O2S:~!#=561SO2S;0!#Qi';1!%R25:~!u{$;!$7n$<Q;0O!%QE,5f!sG'!%Q#$!s3$6Q!%Pw&!#=5,}O3S;2O3S;3Q!%Pp':}O3O6S;!$^N$<Q;3Q;0!%3N%;5!#=6~QQ4RQ:]!#=6~!#=6@@!$3{8U!#=35[!#=3~!#=3R!|`$!#=81!$476U!#=3+RQ:z!#=35S;!#=6'!#3x,:uQ!~82:x!|u0!#E'4?!$dZ$!vo$S;7O2S;8O2Q!}i'!|w%S;9!|z<!%:+D!#=K'2!#TK'S;:!#=33;;!#=3%;;!}3$;<!%:;225O1S;=!#<x+!sl$!%Qh56!#=6%}O4S;>!$3Q;!#8r-:n!vG&;0O2S;?!%6x&;@Q6fQ:q!#dS$;9O4S;A!$6K+!#TJ,!#=//;B!#4D6!#=//;<O2S;C!#TG1:eO2Q;CO3dS;D!#=+/;<!#=+';E!#=+8!ub$O4O2S;F!#=+-!sa$;F!sa$G!#=+T:Q77!#MN%h!#7eCf!&+t,S;H!#=+0;IQ!#;/+!so':!#Q~%;JQ5`!#=+&!$4x+!we%s!#=+2TO2S;KO2S;L!#=/$;M!#=a,w!#;^+!$6iC!#?Y%S;N!#=%+YO2S;O!uc9!#=%$`!#=%0!#?S+~Q4oQ9SO!#is>!t,$P!#isSS!#<{5!~>B@!~>0Q!t</!#=O3;P!#jD3!%N3?!#=L2RQ;H!#ut$S;R!tm'!#AW'O4S;SO4f~Q;Bf}!|'&[!#=I5;3Q;0!$1H,;6Q!}%$!|b7!#4+E!s+2!s%'6{O1S;T!#432UO1S;V!#4K4W!#4K&W!#4K$X!#4K/!%GP-!sd$!#JX8!t=$!se$YQ9eO4S;Z!#4K5!#3y$!{^&p!wIC_Q;7!y,/S;[!wA6!#4k+\!#4k5!#4n$cO1S;]!ui,^O2S;_!#4vDXO2S;`!#4v1;BO2Q;`O3dS;a!#4v0X!#4v+b!#4v9Z!#4v'c!#4v/XO1Q;c!sa$d!#4vG!#3w-;JQ!#7~,e!#3i+!#3@-5a!#3@2!zs'_!zs@!#C<$;8Q9xO3S;fQ;[g02<kS;g!t1$f!~d2Q;8!#@P-O2Q;[Q5mQ;8!#kZ&Q5h!xI16!{x0\f}Q!wd7!#jw<E!#=+8!sG6!#Sx063O1S;h!y,'i!{}/j!|83!s$3S;k!|H'k!{a%lQ68g02JZ!#=o+4;O1S;m!|7-j!|R0!#>2/i!sA,!%hQ1!tr'O1S;nQ!%hK$;n!tD%oO4S;p!||&!v[$!%hK%2KLS;q!$'}%:{Q;0O!uf$r!#=y5!s/%7NO1S;s!uZ/tO2S;u!sX6!|^/vO2S;w!$>T1;x!|oElO2S;y!|o3_O2Q;y!{r$z!|o1l!|o,{!|o:p!|o+|!|o0lO1Q;|!sa$}!%E;>!|M;!#4R;!#f{6!|x9f0!|w>!$@K&;r!#f,%;_!%i/+;oO3O3S;~!sB-CO3S<0!$@g1;xQ6QQ;rQ;^Q;tQ;v!$@g%;o!$_W%!x?$<!$_e&!x$$<2O9O4Q;r!$@}/!yP+;R!yP&!$A&0!sF+!#;w7T!#Ai%!&Fm,S<3O3O2S<4O2S<5!s{/!$3$~!$3$+C!#d&2<6!#OO~!#OO@D!t[47!#OR%Y!#OR5_!#OR~!#ORRcp+01bp+01ap+01`p!$AS9Y!#OR+V!y63U!y6&!&LT,S<8!y6%9!#O|6<:!#IEESQ4!#H@%<;Q!%Zh:!tX%<8!#D=0!#GF'[O2S<!#F0>p!$>3%<=O2S<>!~N%!#<m%S<?!$2M/!sk19!#[|%<@!sv3WO2O2S<A!#v6$!$Tc4!#3z1!#G34C!%8#%<B!#G6$<C!#4D65TQ:sO4O4S<D!$ZFD|!t|&E!v;,\O2S<F!tf9!#J[$c!#J[0!s`+ZO2S<!x/+~Q6hQ;N!tY%H!uU3!#Jk'!t=$I!#`k+<J!ty:!#Jn3VQ!#JnA<C!sx%K!w'<<I!#`{1<LO4Q!$_I:!s|&9!t<-{Q:GO4S<M!u]%NO4S<Op!&m#$!%l/%;uQ!#;~3<Pp+01A!#8w%^!$6F-i2Q2K!%Oj$Q!$Bu'!#7/@!$~l&!&WF/!ts$!#>M%<Q!$C/~!$C/5B!#5P3R!#7,~!#7,:<6!#6n%X!#6n5^!#6n~!#6nR!#6i1!{F$!$CF6X!#6n+UQ<4O!$BrV9P!~V,SQ!%wR:!#6A%3!#6A0<G!|%>p!$@g%<TO2S<U!t1&V!#K~+!#5L3!sk'!#Z@%S<WQ<>!#X_$<X!}>B!#5z7B!#V/-<Y!#3$7!}j%O!#YQ;<@Q<!tB:!#5V$b!#5V/S<ZQ!#Yc+~!#7#-[!#5L;[O2S<\!#5L,]!v79!#5L4U!uJ6S<^!#4Q0!'[u$!vU;<\!#5L2_!#]J4!s]+<5!vX+!#[`&O4O4p+01AQ;up!'%#$Tp+01]!#4w-Q!$CS'Q!#4t%<Q!$CS1!#o#2p!#o#&pO2O3S<`O2S<aO!#o#/5e!#nt'<b!#nt5<!+^K$<b!#nt%5eO!#nt0!sG&!#nt$!s3$!#nt6<`O3O3S<c!#nq+!s9$!$+{&<cQ5e!$+{/<:Q!#8I&;wp!#8,6!#[5A!+zC%!#Q5-<d!#Q5%<d!v0%e!#ZW0!&:^&69!#go6!ve%Q<`O4S<f!$tBA!#B+75!&Vt&S<gO4Q<<Q!#A3&<DO4S<hQ2TQ!#;<$ip!&`#-!&{04EQ4>!uL'!#S~+2S<k!vJ8!#PT1<eO2S<l!#PT2wO2Q<l!%n`2<eO!%n`?!v&$O4O2S<m!#PN-!s^$<mO3d!#h4S:GQ4{!vH&nQ8~Q5aO4Q!#A}+!vu'<A!|Y%!#Dz'o!$RZ4!#Bk&!#6S+X!#3&$p!#5p%q!#ET3!#5pED!#5p/r!#5p6!#C6,s!#DiD!#HT&t!tJ%!~^$O2S<u!tc9!#69$d!#Di0!#6f+~Q6[Q<W!tL%v!#66;!t0$w!#66,x!tl:!#663W!#D\C!$~S$<y!vs<<w!#662z!#I@D!#C10V!#C1%D!#C10S<{!tc,!#97%S<|!#6h+CQ!|6%B!|6&_!#`S5<cQ5e!#hH,<:Q!}L'!|s:Q!$49J!#_Q7d!~'%}!#4d4!$K`4=0!#4w%=0O2O3S=1!#uu3OO1S=2!#^i+<!$Jr&!#hX%!$K5,!tB$!sm$!#u}%=4!#54/!#4F$!s2&HQ!#JqO!$/V$=!#;;'<KQ!#J3&!#I\$O4S=6!#5C8EQ!#51+S=7O2S=8!#54F=1O2S=9!#541<kO2Q=9!#542=1!#54@!v&$O4O2S=:!#54-!s^$=:!#54P!#4{$!#8K$FQ<oO4S=;Q9UQ<sO4S=<!w--vQ!}C25aQ<yQ!|2'!{41!v6%!{4?!#=%$<=Q;!xW$=Q=5Q!#h\$==!~w2Q<=O2!%uq&=5Q5mQ<=!$,;&!$Ut%!xH&6!|+/!x5'!wk:!|+4!#h014!s%N!'6~$S=>!|$3!|2/?!s95@!|E'@!{V%AQ!&,J7!sa$!|:&!&,B$=>O1S=BQ!&,B$=B!se%CO2S=D!|:&!uu'7Q!zb:S=E!ze1AO2S=F!ze2=8O2Q=F!ze4A!zeBD!ze+G!ze0AO1Q=G!&+U;!z2A!~:>W!y8&!#7c&=H!z]<!%k_$!z\=!&,<&=8!&,<+=CO!&,<$Q7UQ=7!&,7%=CQ!&,+$Q!&,#$<:Q=EQ5A!#^V%B!#T8}<7!#d$~!#d$@E!#?M$=!&GG-=J!#T;%Z!#T;5`!#T;~!#T;Rdp!#d04!$Jx6Z!#T;+WQ<{!#T;3!#6W2!#68$!zy&!#CKGf0!vg&K!#O\6=L!#C9+!#C6-!{}5=!#_f0=K!#;'$M!#7D9!~p%!{f77i2R1z!x$$Rg02aNS=NfCf<O!'MG$!&%I/<6O2Q1oQ<6!&%I%Q!%sv$8pQ1_Q<6!#[j'7DO1S=OO2Q2!'AH%!sq47!sq&7!sq87!sq%!si+!|d~!{+$!|d~!|d?F!#_<2=P!|a&[!|a6a!|a~!|aTe!|f6!$>N6[!|a,X!#Gb2W!#Gb%E!#Gb1=Q!}0D!s+5:sQ5T!|U&R!{h$gO4Q!#L'+!}I'<!&Iz%=S!#]]-!%/n0!#Lq&!#No+!#Yv%uO4S=T!$zz@Q=J!#Iq+!#Lr'!#N=D!#P|%=UQ!#N='^O2S=V!t49!#N=$e!#N=1!#QV'~Q6fQ<@!#F\$WQ!#N=:!t0$X!#N=+=Y!tl:!#<l3X!#<l0!ux1I!s>%!sd9Q=X!#N51=Z!#q75!vs2QO!#R54!#57&D!#57%C!#57%!+ma3!#4&/=P!#4&$=P!#4&6!}P%G!}P4[!#4A2!&D-$hp+01gp+01fp!{}:!#g+1!|/4!{v+Z!{v&!&bj,O3S=\!s5'!|Y,!+i>&=\O2S=]O2S=^!&c0$=!u8'H!#9_%!+V1,S=aQ4S!si,SO2S=!tq$!$I#3!w;&`O2Q;!%bm+!%l68!sR&]!'Ry%p+!'dG8Fp+01kp+01jp+01if!s7$!%U++Ef1!%bQ+h!%bQ6h!%bQ/=c!%bQ;h!sW-!%bQ-hO!%bQ:!tO$O4S=dQ=c!%bW%i!%bW1i!tE%e!%bZ%\!&E6$=f!%b]+\!%b]4^!&EF6=gQ82!%`o9BQ=^O2Q!&=E4[!&=E&!&=H'=hO1S=iO2S=j!&=M,=kQ=j!&=M-=b!&4w$=lQ=b!&=MI8:Q=kQ=!&;K92BQ!&<xF8>Q=jQ=b!&<8_!&;_$[!uy%!&;_'[O2Q=iQ1S!&:BQ=hQ1S!w/&!{g%mO<OBS=n!&;>/DOB!u1&=nO<Q!y,3=eQ=fQ=g!&:RGQ!&:CIQ8G!s+$H!s+$J!&9y&!ts$oO3S=pQ8LO3Q8MQ=p!%h9A!ug$!&9t6!st$q!&9o$=q!&9o0b!&9o`[!&9U+=\!$$i%=rQ8QO2Q=r!&9U+=_Q=^O3eObi2S2_H!tz$Si2T2SZ!s2$T!&AY$n20!#|S$1012!#|\%i2U1a!tO$UQ<Bg02bcS=sfC!#3@+c!#3@6c!#3@0t!#3@;c!sW-!#3@-c!#3@?@O4Q=t!y6&d!#3=1dO!%nn+W!%nn1W!#374Y!%nnI!y}?g01c]S=u!z&9t!s=9!%oGD8J!z4&S=v!sVBJg01[]S=w!{+'t!&Nk,S=xQ2SQ4VO1Q=xO8!{'AS=!sy$1u!#=]&pf!x3$zQ1rf1!t$%!&S/-JS={f0fJfCO2!{5N2O6!&@|$OB!s8$!&@w$Q!&549Q!s+$N!sV/!s-3!sf$!&5t;!sf,!sT%i2V3RD!sC%Vi2W3BR!s3%W!&,0mK!&,078aO2S=|!&+|&!&}q~!&}q~!&}q=8a!#Jv$}O!&+|8=|O3S=!$i3$=~!&+|0FQ6k!t:1!%nV1OQ6!~:$!%n^1!&`#&mQ6\fy!%n=+=!,5>+!tY%8!#z]$6gQ2NQ6nQ2Q!&`Y&OOftQ4B!&x%8!&8@N!&,'~!&,'P!x4,!&FJ1!&8D+!#E;+!&;X-!x<+!&&n,!s-$1!&8B%!&,//!sj$I!&%s/!&&`,!s-$2!&8L%!&,3:!&&K,!s-$3!&8V&!&,7-K!z&3!-+0&8!s-&4!&8`%!&,;'RO!&,;6!%vy,!uS%!&8j%!&8l'!&,:':!u='f5O3S>0Q!&,<-L!sC&:Q>0O3S>1!&,7+:O1!sk,7f6!s^+f;!u_'f6O3S>2!sx0M!sC&;Q>2O3f3O5!sw'7O1Q!&-''Wp!%KR$!w6-N!s`&<!v0'f7!w6'S>3!#<1'9qQ8eQ9bO1S>4f5Q5@Q1@Q!&,s$>3Q!&,a2\!#=t6\!#=t/>5!#=t;\!sW-!#=t-\!#=t;fxO4Q>5!#=q%]!#=q1]!#=q,P!#=q1P!#=q4R!#=q6!&'p=>4!&'p&8m!%G1->4!%Kj,9sO3!wO,X!tY&!wO-!%b],!yz%f8!wO,6Q1SQ1^Q1>f9O2S>7Q8e!{B&P!#U7$1S>8f6!w^16Q8h!,xl$!wc0]!wc7]!wc19!wc<]!sW-!wc/]!wc=yO4Q>9!wc&^!wc2^!wc-Q!wc2Q!wc5S!&2F~!&2F/=o!&2FB7j!&29<!yD=8!yD7XQ>8!&1y9>7Q!&1q'!#P}+!#Pr'!#IB%!y-%:O1S>;O1S><O1S>=O1S>>Q1_Q2KQ!sC%?!wa$!-2>'>@O2S>A!#Q='!#YP$1_Q!sO&!x}&!&m5->!$L,,S>DQ!sd$!#QbI>>Q>D!#OqQ>=!sZ-!s]+K!s]+Q8N!sS%S>Eg01c9S>FQ><Q>C!s[<>EQ>FQ>;Q>B!sJC:Q>?!{N&>?O2O<!s$%Q>AQ>A!s?'AO2O<!|o,^!|o7^!|o1G!|o<^!sW-!|o/^!|o=zO4Q>G!|o&_!|o2_!|o%_!y>&;O2S>H!sJ-Q>H!}9-S!}92S!}95U!#Lie!}7BH!s+-K!&fk$>I!s-$Q8M!#T%2!{&%JO3S>K!#SvQ!#b#%N!w`/!&3k,!#T;$!t-%M!#T3+!#SG'fAO2O1!#T=Bi2X5cstr!#32$X!~r/!#TL+!&fp'!#8^&P!#8V%>!#>k&f9!#8^$S>NO2O1!}-$!#TZ&!#@6$>N!u%$!s4%f9O2!u1$O3S>OeQ>O!z_,_!z_7_!z_1P!z_<_!sW-!z_/_!z_={O4Q>P!z_&`!z_2`!z_1<O2S>Q!z_0Q!z_-T!z_2T!z_5V!z_g!#TE9=v!#Rr+v!#RrB!t1$qQ=z!#RV-!yV/BO2O1f5!#R`G!yO0!uf'!xX$:O2O2S>ReQ>R!&Cd~!&Cd/Q8pfA!#kE2>SQ9HO2f<!$V#~!$V#-RQ9Ip+01W!#w/5]!#S$~!#S$R!#mt6!$Uz2!u?$!#S$+T!$[v=!#DY$f<!~o%TO3O2S>UO!#S>%!wF$2f<OMO6S>V!#S%%Q!#s_5ZO2S>!%{h&S>X!t[1!#Tq1ZQ<Tp!'56:p!#m\0!#t3/!,sX/S>YQ;!s_$!,sW,>UO2S>Z!#Sx/>T!sU%[!#vI/a!z#%\!&C4/>!%|j&S>]Q2Qp!&E$5O!u>$@Q4Bf~!#TW%!,sv'!&CCM9`!$gQ&!&o@5>[!#x2+!$VY+!sJ';L!$DV'!#zn%!$Xw1;NQ<U!$h5$!$O9+w!$Tm-!$XG9W!$Z~,!tZ+\!tZ,!%4l+~!$Y=+!sN'XO!%2$?>Y!#wv,!sB3]!t2,!$w3:>Z!#yq'!$vv+O4S>!{i$@Q58!wV5!&BBX!$^SC!|D%!s-'>f=!|L%_!yO%`!#}6,!$Eg'V!ul$!$^C1!$]y/w!$]/-S>a!wi3!$\T-5a!$\T+Q!$\%1<^Q6[Q!$Zp?!uB4!|j%>_O!&?40!yF'S>bO!$[8'58p!$[89!&?::>VQ!wk?!&?=/!sO'!&=;->[!&,E$>c!&?@7>d!xg8!&?@@!v~/<[Q<]Q!uZ-!#p,$!uY=<!tm4!&?&:>dQ6QQ>c!&?&?>cQ!&?&4>`!&?&M!&d4&@f?!#\k&!&?$~!&?$0=JQ>SO2!%<Z%!#=B~!#=B$=PQ<Rp!$5K~!$5K~!$5K]!#=J$f@!#3t$e!#=B$f!#=B'@O2!wL$!$lrA!$5D$!~p>>!#=Z%!'e6,!$5m'=SQ7;!$5\3!$59/w!$4s8=WQ!$33O!#=~+!#4=&8~Q!$2WE>fO!$2W>6sp!$2W9!&:hJ!&nd&?f>!|z0S>h!$vc%C!#Mc&pQ5fO3S>idS>jQ>i!$In$Q5f!sD$!t4$4X!$Qy%!t75!&n;&BfA!t7%S>k!w`%lf0O2S>m!t>$!{d$Rf1Q1pf0!$hm$!s~/!x5$1pO2S>n!tn&U!xT$l!tS/f0!sJ&o!sz/0Q1NQ>k!-dH%61O2S>!sL$qg01d^Q>kO1S>r!tC/>!$#R$S>s!t;%1!#X[$X!t8,1!u3%t!sF&MQ!#kc&S>u!$/V%>vQ89!sX,2f!tH$w!sX$S>x!#NG%>x!sd&3f2O3S>y!s>%g01f8!t4%f1!$#:'00!&-j$!&3G&!'A}&>!#zM$BQ>v!xn$:!s+$IS>{!ut%!wW/!#mi&DfC!#kr&O!$U\P!s%~!s%$22O1!s$~1O1S>|O2S>}!'Lg%S>~!{S&!s9$O3S?0!%#L~!%#L0I!#PE2?1Q=JO2!$ib%!$He~!$He-J!tU42Q=Pp+01_!#:@5e!#:@~!#:@Rip!$?z4!$?p7!#:@+\!#:@2!$?x%f!#v@&EfDO3S?3O3S?4O3O2S?5!#:C'DO2!wf$!%$7G<EQ7;!#7q$!&Nk:!tZ%?4O2S?6O!$FY,!sK$!u;$O2S?7!#9%=!uK$O2S?8!#9-&9U!#;%&!#N;2!se'6[!sP$S?9!sp3]O2S?:O2S?;!#N@$!#MJ+wQ94Q=UO!$IUF6f!t/&<!u@,bO2S?=!u~9!#R2$!%J;$!uz5`O2S?>!s`'~!#<1,j!$Lt'??!sZ,!#Ro+!#U7'!tK$@!%ZRS!-%?/S?!&dH'!&GA:1_Q?@!%Y~3!%tz4!sZ/?5!#>c/<t!#>1-HQ6Dp!'>B$Tp+01!-%T-!#;R&?6!#;R%1BQ1Nf0Q>|!#;{$!#;O,!,|m&?3!~I1Bg01fXS?C!{i%?3!$~b'BQ1NQ?B!ss,!t<&!|M&VO2!tD/Q8N!tE>fEO2S?D!tG/EQ!tB%FfE!tA11_Q?!+\p,!tN5N!#qT&!t$$FO2S?!+nL,!t2/G!sc&!tu&!#>d$!tl,?Gg01goQ!sN$!#g<+k!#g<6k!#g</?H!#g<;k!sW-!#g<-kO!#g<:!xU$O4Q?H!#g?%l!#g?1lO!#fu+_!#fu1_!#fu4a!#fuCa!v`0KO2S?I!v`9J!v`&!t,$?!'h:+!s<-!wV2M!sg/!x52!tb1f2Q7oO1!#hQ&BQ1UQ7qg01hRS?Kg01i>S?L!'W_$igS?M!s1%jP!sR$b!tr+Ng01k1S?!$Bi$hO2O3S?PQ!sa$Q!s<%!x?+S?Q!s9'LO2S?RO3O3g01kZS?!$^U%7q!#<j&!'Yx%lFS?T!sr$!s+$!'Z+$!~m$Uf2!#|@&O4f!#|L'O4!#j\Nu!$@-U!'Zb$6O2S?VQ8MQ!#rO+!s}_?VQ=wg01ldS?W!vk$oQ13Q1|O1O3S?X!t23!$B9\>I!sr'!sS@>IQ!$B1'!yV$!$B1&O8O8!#n3Bi2Y4__x!#XA$Y!yy'q!#I%&Q1_f1!#u&$?YO3Q1rf3!,6,/!$Xm%f3!|$9ZO2Q1rQ?Z!{@6!#oM-!s+$Yf0!#?]2e!#?U%SQ2_!#M6%?[Q2cfCfDfIO5!#op,F!#op4i2Z!'j@%!uv%Z!#o{-!#6N,?G!#69$!#53'l!#536l!#530\!#53;l!sW-!#53-l!#53?IO4Q?\!#53%m!#531m!#53,`!#531`!#534b!#u&Gp-0!u4$!#u,1!}w%!}\&f!s658FO4O4S?]!}vC!#}LL!}`%zO2S?^!#}O$!#}T'L!}jg!|^%?^!$Kq&?_!su'g01mG!s`7f3O6O8S?`!|PE[4__p!$BS$[!vr'!#ME$L!yn%=zf3!#RT%?a!{]4[!&^A$2cf7fCO4!{9-!$2BA!s+$=!s+/!#xi%!s4%M!sF4M!tr$!&^t&>h!%BG$!#W\:>m!sF$!#Vy8>n!sc%!#Vf4>o!s]/0Q>qQ!#V<,>s!s^%1!#V10>t!'gZ&mkS?bQ>uO1!vP'cQ?bQ89O!#ZR&>w!sR$S?d!{?&?dQ?bQ>y!sY'g01nD!#UsC!'sj&?e!t[&?c!wU$<!s+$0S?fQ>~Q?bQ?0O1!%Ed+?8Q!&afBef!&af-!&_-9!#F[%!%<h'JO2O1S?gO2S?h!%F;'?i!&`t5\!&]i&!sD%!&`t7IO2S?j!&`t$?kO2!&`q+9tQ!t/+!&`I,?jO1S?l!uN,5`!sN,!&`I0?lO2S?m!&`I=?k!&`I$Q9w!t#$!&`D-dQ?!'so'O4f<!&`D4?8!&`D2\!&`D0?!%t1%?nQ9zQ?!%sU'!&`1&Q!&`+'dQ?n!#6p'9|O5S?oQ?m!&_x+!s5$!&_x/!#Wv|?2Q=PO2fE!#W_~!#W_3K!#W_3pQ=[!#9/$!#W_4f!#W_~!#W_R!$m&$p!#Wd/!$pV7!#W_+]!#?$2\!#?$%JQ1VO3S?!,k8$?rO2Q?D!wS$!&O-+!s+;<tQ8~!#Q1$!&\#:!#PF%q!#R10!#Tw+!sZ'?;!#Ry+!#V|$!%X{1!#Ub&!#Vk+!+k?$?s!#Vh$!#WS+wQ9;Q!#U#$O4S?t!#VkA!#Y[%S?u!#V1+cO2S?!'nX9!#?_$!%zC$!uG,!#YZ'~!#l|,jQ6h!t'&w!t[%x!#Va;!tA$y!$yS+?z!t}9!#Vd4]!{&,!ta+S?{!#[|<_Q?y!$yK1?|!#ZK/!s]7?r!sU+!#Zi&S?}!#Vj+IQ6Gp!'kW$Tp!#`y$!#{%%:2Q!&iK1!w[/?xQ!ub2?{Q?hQ!ta'!t21:9!t28O7S?~Q:<Q:=Q:?Q!&ga3e!#5x&:!&ga3?gQ!#{h$!&gQ0Q!&gLN=UQ9!+|4%!&NK:!#jj-!$Wh&GfFO3O3S@0!|,2!+y43?s!w?&!$-t'!%q81?u!|,3!$&o$@!'Ju%!|\,wQ9UQ!zN%O4S@2!|,B!~?&S@!'Jk,dO2S@!#vE9!#WV,!~N7~Q9MQ?9!tJ%5!{t<!t0$6!{t,@7!tl9!{t5^!{t7@8!#4O<_Q@6!{t2@9!$3A7!x=:!}:%@0O3O2S@:!|4-!#45$S@;!w3%!&g6$JQ:P!{2%!&gH&f!&gH3?~O2S@<f0Q:RQ@<!&gC+Q:SQ?gQ!&fuJKO2O1S@=!&fI+@>!&fu@?g!sR-?O2!&Rc%?gQ:ZO3S@@Q:\Q?g!&f]3@@Q@?!&f]~!&f],?pQ=[O2fF!#>n~!#>n3L!#>n2@AQ=ap+01a!#>n5g!#>n~!#>nR!%+w,p!#>s&!%0K7!#>n+^Q@:O2Q?F!w-$!#>I+!#36-@5Q!}N2@8!|3&!z1$!|U'!{f'!{d&9!{d'!{b$!#8t+aQ!&d>1!t:K>!t:=e!t:8O7Q:hQ:iQ!&bFU??Q9!#@:%!&I[:!#89-!$h4&HfG!#89$B!#89/S@CQ@!%^A3@!'V@$S@DQ:H!#8?'!%d=0@!'VC3`!}k%!&xi$S@F!#8q,w!#6t-GO4S@H!#8EA!#:m%S@I!#8E+eO2S@J!uj9!#Zh,!#:f6~Q9TQ?<!tO%K!#8E;!t0$L!#8E,M!tl9!#8E4_!#8E7N!&bJ>@L!#8E2O!%wJB!#8E2^Q@B!#8E$PO2S@!,Go&!#<P&S@R!zL,K!zL&J!zL&g!$>;6jQ:YQ@=!&bP$@>f0O5Q;4Q!&_z~!&_z%@AQ=aO2fG!#6S~!#6S3M!#6S3SQ?1p+01b!#6S5h!#6S~!#6SRlp!#6X4!%?}7!#6S+_Q@PO!#~K&GO2!w5$MO6S@!#5='!}N-@KQ!{f2@N!zK0!#>-4L!%ne-@UO2S@VO2Q!{?'!zM%S@W!zPBQ;<Q!&^:=!#4b-@D!&M/,@XQ<FQ@G!#}w$@WO4S@Y!t8%;B!t88O7Q;DQ;EQ!&\JU?wQ9!&%]$!$N75!#704MQ1WO3S@Z!#7#1[Q@!%iX1jQ@!&rK%@\!&\E,!%LM1@I!#7#2!%$&$!#6|$]!#7V,w!#5S+!$%1C!#9R%S@!,#\,fO2S@!'d;9!#i},!#6v+!#9H+~Q:HQ?uO!$$k>!t,$`!$$kS`!#6p5!z]BM!z]0a!t</!#7D4`!$%?3!&>s?!#7A2_Q@Z!$?G$S@!,XU'!#;L'O4S@c!{l%L!zZ&K!zZ&h!#7>5!&\E2@TQ!{?BQ;XQ!&Z@7!|2%!s2&F!uJC_Q@!&-1/S@d!uB6!||,e!tc&_!||<aQ;bQ!&XPI!|&/@\!~G/f!{t,!{Q/5a!{Q3!w+-_!w+C!%ns$@V!#cK$@gQ@d!%ns%@!//+2Q@V!#9,-O2Q@dQ5mQ@V!&XQ-!vZ06!x+0!vGAQ;lQ!&UH'!sR'!&PL%!&>K&@Q!&=w&@h!&?M7@i!wK<zQ;{Q!&S+@!w%;!y><a!}F7!wT;!$TS$!wS=!$TS&@hQ;~Q!&Rc3@iQ6Q!sC$!&Rc3<1Q!&RM%@hQ!&RM7@b!&RMUa!#7l%OQ2C!$JX'!&R?~!&R?7P!#@=1Q@AO2!#Sl$!#Ai~!#Ai/Q!#Ai3jQ@Sp+01f!#Ai5l!#Ai~!#AiQ2!z3$op+01np+01mp!#iB9f!#Ai+c!xw3b!xw&!$w@&LfK!#Mo$k!#HW$lO2Q?I!w\$!$A]G?uQ:H!#?+%!&0K9!tP%@k!#:+0!#=5'hO2S@m!}U>!u>$!}J,!%d8+!$?<+!sb19M!#>C%n!sm3dO!#?I&!tN,_O2S@o!~}B!#<{4P!#<{/p!#3D6;OQ@I!#@EH!$A>%@q!tf,iO2S@!,<w92K!x~$O!$BP8gO2S@s!s`'~Q<GQ@^!#@R?!t:$t!#@RSc!#@RB@pO!#@3?t!#@33!%gi+!sZ7@lO2S@!,au&Q:tQ@!'qA%!#7?$OQ!&QS$N!#7@%k!$BO-i2\2K!+KQ$\!&QSI`!|4&NQ1m!#651S@v!$VD$=mQ!$A5%S!y:&;0O2S@wO3S@xdS@yQ@x!$%>%@!t,%!tH'!$Yw<!v|&!tK$QQ2X!$3k%@zO2O2S@{f0!#by$|!$Y}1S!$&&,!t//!vR$!%;j%@}!$Z&-@{!ta2!%Yp%O1S@~!$Z/0@zg02Kj!s-%MFQ@z!$4I'21!$4I521!$4I/A0!$4I:21!sW-!$4I,21O!$4I>NO4QA0!$4I$22!$4I02!}T%!$4I$e!$4I1e!$4I4g!$4I7e!$\j&Q!,&4'!s4$!,&4$>p!sV'SA!$+R%!,%L%!,%t$61!,%t+!vc$?!,%k/!se,!zR$?!$5`4f4!$BC$A!%7?'UQ7qQ?K!$AV2=hO1SA2O2!s?'PQ!$AT$Q!$AO8!$6KA2Q?U!}D$!$6HA!$4^+!$5UXJ!%4w+?^Q>JO3SA3!$6WgJQ=wQ!$A'K!%[iD!su$!$B5';O3!$@\O!s+$!$@T&=z!#36$f1Q1_f!%4M&Q1rf!-OX0pf3!z$$f3!y@$!$@3E2}!#3I2m!#3I%[Q2y!#3I$fKfLfQ!$@0/!$?e$!$7{:Zi2]!$@<%!$7l$]!s+$!%\y+2SA4!#3z1@z!#3I&A5Q6tO3g02NVSA!#4H1!tz1d!tz&RQ2\!$ci&SO2SA7O1SA8!$f1'!$fj$?!%rr%A9!$7}%!}4$!sE%A7!$70$A:!t>,A9O1SA;!#5#%!$75$2O1QA7O1f0O4QA:Q?eQ?f!$Cs4f!tg&!&s9&PfO!tn$3O2SA<Q1Sf1O3SA=Q?b!#8X%!s<$O3SA>!$7I-!#?l'hO2SA?Q!'Et,!$7V621!$7VVR!w=%@O2SAA!$7V'AB!$7V5h!'FB&!sD%!$7V7QO2SAC!$7V$AD!$7V1!t/+!$7V,ACO1SAE!uN,5`!sN,!$7V0AEO2SAF!$7V=AD!$7V+AC!$7V/20!uB2!&Ax%!$7h+G!$7h4A?O2!'I/+!uz-!$7h&A?!&C8$AGQ9zQA?!'H{+Q!$7h020QAG!$7h0AHQAF!$7h+!s5$!$7h~!$7h,!#LH$V!#Eb$A!&:V-AJ!sC&R!#Le2AKO2fQ!#N9~!#N93W!tR4L!s@&S!s@4Mp+01l!#NP422!#NP~!#NPR6p+025p+024p+023p!#Nd9l!#NP+i!#3e2h!#3]%VQ2jO3SAN!#3_$OO!#i`&QO2!wq$MO6SAP!#Je<!s+$@qQ<u!#Jk$AQQ!$6C:!tQ%ANO!#NQ8nO2SAR!#HW=p!#JR%ASO2SAT!#NW/SAUO4Q@!,e}9<<!tk&V!sv3j!#9B$W!#N]$!#g{4!#NPCV!#NP-A!$}]7!#ON+jQ:!-/|$SAYO4O4SAZO4SA[!#NgA<F!s[&\!vL,oO2SA]!tw9!#Eb$6!#Ng9mO2SA^!s`'~!#R/,jQ;!+?k$SA_!tm%`!#N{;!tN$!+0]+SAb!u29!#N~4i!vB6SAc!sP0AXO!#O%>A!+0m1SAd!#j`/!s]7AOO2SA!&et&!#OY,j!#VJ&SAfO4SAg!#O@+U!&kt%T!#O@$21!#bJ'5!+#tW!&[@5Ah!s95i!&Qy%AiO2O3SAjQ:3Q!+#]-!'DR-!sg$!sM$kQ!&Z{$5SAl!#i;/!yw/A`Q!wq2AcQAAQ!v`'!uu%SAmO4SAnp!&4Z,1!'D,0;sO1SAo!u-+2SAp!vJ8O7SAqQ!&Rt-AjO2SA!-,5'!&hi&uO2QAr!&Rt2Aj!&Rt@!ub$O4O2SAsO!&Rt,!s^$AsO3d!$>X321!#<h&SQ;2!$>X0A!&oi$!$>X<Ak!$>XCAf!yu$!yi$tQ@!%3B?!#7,$WQ2mO3SAu!#5r0A!&u:1jQAW!#5M1vO4Q!#Ym+!tM%\!#5<2!%/l$Aw!#5<%!#5|1!#5<EW!#5<$SAx!#5?%y!#5?6?>Q!#3?&z!#\lC!#9#'{!#4I'20O2SA!+Hv9!#5'$7!#5'/SA}Q!#9%+~!$H`,jQ<G!t-&~!sP$B0!#4y:!tD$B1!#4y+B!#\yKj!#4y6B!$1[/QAy!#4y?B1!#4y1B4!#:#D!#=b0iQA!/1[$B!$xe,@oQAYO4SB6O!$?n,V!'@x&uQ5C!-D=$U!$?y&22!$?y3AqO2SB7!$?y$B7O1O;!#E,%APQ!~|'!~U:Q5!'`vF!#5|44Q!&al5E!s%1|!#601B8!s3/!0kR3SB!'at4B!'at&B!'at$B<!&xv81OQB!'al0!'K>-!t:$!sA&!+AD$B8O1SB=!&},%B!-49$B>O4SB?!%REA!#Aq>_QAOQ1b!ut$5!u7%@!zk%A!#35,RQ!#A=&AZO4SBBQ2TQAmO4SBC!#7q8EQ!#7i/BD!#7i9!#7f/B<O2SBE!#7f1ApO2QBE!#7f2B<!#7f@B!-44'B!'bb/!s^$BF!&kCP!#6m$5a!#6:$!#5s&!#4<0B0Q!~@2!}h+!#5F'!#VF$BGO2SBHQ!}I'!|Z'!|X%!vJ%U!vJ&2!#{b;Ae!'%Z+B!-5A$BIQBA!#{m%B!+x&2QAeO2Q!xM%QBAQ5m!si$M!sc$Q5hQAO!sD%!#{c+APQ!xO'!x0:!&tf`!s2%z!|K,!-DN4BK!s95L!|q'L!{l%M!|q0!&th-!sd$!&th8BJ!|q0>@!|i&!%k#%BNO4SB!%\00!{^%!y$&!#@~3!|o:!#6H$>!|d&P!#6F&!#AQ3!#DH&!#AK54Q7OO1SBQ!u{+2SBR!|`HMO2SB!,rm2BDO2QB!,rm3BM!|`B!-Fw'B!,rm/!s^$BT!|`W!vR:QB5!zI$SBU!#@E1!}1/SBV!}4?5aQ!|r=R!|rJS!|r-!-M8$BWQBP!|r'W!|r4S!%qZ&2QBP!|r$S!|r$N!&uV'!x{&6!'~>':SQA@!$T5B!#3:$X!#A]$BYO2SBZ!$T+@A@!$T++B[!$T+'A@!$T+$B\Q:\QA@!$T+3B\QB[!$T+~!$T+,ALQAM!141$!#ZY~!#ZY1X!#Z?2B]!s@&T!s@4^p+01m!#ZY53!#ZY~!#ZYR7p!#Z^41p!#Z^5!#ZY+jQB5O2Q2q!wE$MO6SB!#I6&!|fA!#5>=j!{a&!#EJ'`!}9T!$Ti5!t]AB!#VJ&BZO2!t:0SBa!#Hq$b!t@%!#@24!#6P0c!~r:Q!+9g1BR!+9g&!$UMYAYQ@!+ra%!$Ra:!%9{&!#H\+j!#O9%X!#l/&fS!#l#'Bd!#6,%e!#6,/!-mf3Aw!#OL/O4SBfQ!$-,1!#MN&!tW%p+01l!#3I$g!$Ed$Bh!#O~2!#OOFX!#]e,!#OI77Q!#Mg$O4SBi!#OIA!#Rc&B!tG&!{T$O2SBk!t`9!#OI$8!#OI0Bl!#Re,~Q?=QA!-eV-!#7~0!t0+m!#O5,n!tl9!{}5k!{}3o!$VI>Bm!#Nx2p!#ScCBdO!#S42SBq!|},WQ!{D%V!{D&3!#;88:YQBG!$V-$BZ!$Ey,B_Q!|S'!|4:!#D6D;UO1SBr!#CT4s!#CT&s!#BW$t!#CT/5G!#C9,r!#C9%!'zU&Bu!#3/;!s+%!#Tv/!w6;!'Pj/SBv!zR4QB2Q!#3R$!uz%!&nr$!#305SBw!#B]0tO2SBx!#B]2cO2QBx!#B]3t!#B]Au!#B]'y!#B]/tO1QBy!#B]>!|`5!{d/5a!{d-!{<2Bo!vM0!~75T!#hv-B!/Oz$!zo'BqO4SB{!zC,!vW%!zCB5EQBZ!$I,$B|QBv!#BJ&!/J+2!#8?$!x%-QBvQ5mQBZ!$I,-!xL06O5!'1t%B_QBw!'1t%WQ1!'1t~B]QB^O2!#Ob$!#@r~!#@r/Y!#@X3}!s@&U!wr&~!sC-C0p+01n!#@u1SC1p+024!#@x~!#@xR8p!#@}42p!#@}5!#@x+kQBd!#t-'SO2SC2!wU$MSC3!#=C2!#;V-!#;0-=L!#:A-!|\?!#3m;z!#;>7!}//!|9I7!$9y$!z{&S!z{5!w|'!uTM!u&8B]!#=57!ur?=L!#3P?=M!~y0!ucO!$<I'7!$<I67!$<I/C4!$<I;7!sW-!$<I-7O!$<I>TO4SC5QC4!$<L%8!$<L18!tE%6!$<O%kQ1RO2SC7!$<R+k!$<R4m!$<R5SC8!&?|9!$;44!%M'$NQ?QO3Q?R!$:|B?U!%U+-SC9!%J7`!%J'$4!w9+:!%Tj8!$;8KC:!%R{%B@O2!$9G+!$9AN!$9>&>MO!%t|&!$9K%!sz%!$8t7!#H3020!#H'%^Q32!$6u&wQ1BfYO2fOO3!$8w,!&U2B!$5S$2qQBU!$E5'C2Q!#9a~QB}QC0O2!#='%!#9a~!#9a-Z!#9a2C;QAJp+01o!#S>55!#9D~!#9DR!t`$!#9I13p!#9I5!#9D+l!#NW2k!yJ&YQ2r!#NN%C<!yO+TO2!wW$!':gEA_Q?!+$/%!$kh9f0!#L0,Q!#L]+!sQ'Bg!#OF1Q@!/Ah0Bj!#OC2mO2O2SC=!#wi%!$Vy>QB}!#:W5!#w7C!#RI%SC>!#Nl+!tB$?!t49!#6R$9!#Nl/!#R&5!sY/C!v6,Q?vQA\O!#O/>!tK$!%pOTl!#O+0!v81~!sp/!#>:3C!%pW4!#<j@C<!#<j7!#;v$X!#;v%W!#;v%4!#;v5=NfX!%i7$!'HO2B]!#<$$B]!';K6B]!~'%!'I:?B}!si&!/z0$O2SCA!sl1}!sl2SC!#5M~C;QAJ!1]`$!#5M~!#5M1!'>V$SC!&d'-CDQALp+020!#5P56!#5P~!#5PR:!#5U54!#5U6!#5P+m!#5P2!0TI&ZQ2u!#5P&!/f/'fUO2SCF!w]$!#5SF!$&D$j!|%0!{{2F!|O/!#3E+!sR'C=!#5T2!#3v&1j!~E2!#4:&!#5^+!0A2$!#5[$r!}Q@;!#3r5!#5[C!#8#%SC!,-b+23!#38:!#5X$:!#5X0!#8<4!sY/A!'KA,@4QA{!#5X?!wp$H!#5XSm!#5X=A!'Ip@CH!#5X4!#9b?CE!w,-!#9b+!#5X$Y!#5X%X!#5X%5!#5X-f!'Im2CD!#4]$CD!'Im<\!#@R3I!#4q1Q=NfYfQ!#5f$CAQCB!#5q6C;!t:&;!t:7C;!s{3!$Lu~Q8pf_!uN4J!v-$fZ!#6&~!#6&3`!tU2QCI!w~$!#5|5;!#5|~!#5|R?p+02>p+02=p+02!}m$!#Db65!#5|'22!#Jr21!#5|%_Q36!#5|&KO2Q3:!wM$!#5rEC>Q@_!}%-p!#k[$SCL!|J33;!|n,!#3n'7!~@3!#D322!~2-!#6;+A!+479@4!~\4p!#3Z$!#6?&!#eI@C!#4Y-!/Q/,!#8M%!#6MG@J!v,128!#6J@?!#6J0!s]+6!v9@!|8$!ty+!$t+,?=!ty+!#6b;8O2SCM!#6bR22!#6b=CC!#6b@M!#6b3!$Mf+!uU8!,ab,@sQCG!#6b-^!#6b%]!#6b%:!#6b@I!#5N%I!#6b<]!~c3!#5b17Xp+02!|B$Ap+02@p!}8:!v~$!#@O6!}B&!}1+4!}1&!$}~&^!'bN/3SCNf]!}p,5!}p3!se,3!&Z+%SC!$W0+]O2SCPO2!uT&b!uT3!s=%^!#DT%Q!s@0!t=%>@O2SCRp!#P~6!wh&Q!'Y~'!%Ci6!%$t$!sR'O!'9_$!'\x?2Ep+02Dp+02Cf!'5q$p!&n6&_f6f!-wM'!v00CNO2O2SCSO2!$wb%1_QCP!u7&TQ1!'P|/!wP$f0O2Q!13D$!s7%!v{3!'=]&!$x#&_!wb1!{-$!$vl%!'Xb425Q!'-A$!&v3$]O2O1SCU!$0H&CUO2SCV!sR+2KQA!sH$WO2SCX!#[f&QCVQCR!'-&LCVQCV!v?&CVO2QCXQCR!'X2d!#i<$!';I$!v:%O2QCWQ>@!'/?QA2Q>@!to&!v%$<OB!',],2B!#dk6B!#dk0Y!#dk;B!sW-!#dk-B!#dk?_O4QCY!#dh%C!#dh1C!sa$!&~#'_O2SCZ!sJ-QCZO!$zX'27!$zX027!#e+329!&~#L!&/{4!#dC,!'ZMN!#cH'>JO3O3QC:!&/=$!',RI!#cK4!{M%f0Q?YO2f1O2Q!',B+!$u6+!{c'eO2!$V<$!&,0&!&~sM!',D'!|;1!',O$!~T$1O2!','+!}5-CTO2QCPO2QCSO3eQCOfSO6O!/c^$Si2^3SZ!#w{$^!'Zs<!tS$U!sY'_3SZ!&0p$_!sYCQBef0O6!s3$MQBXQ=sfSQ!#kj2C6QC7Q!#jr7=yQ={f0fZfRO!'V'QQAxQ=sfW!t=W^fSO!'WBW!s6$K!'WL0212\!s+$M!s2-\!s>1012\Q!$#I$@v!&1L$!%0Q:@|!&2i1!%/e-@}!&2i-!%/M-@~!&2i0@zQ!${I,A5!s^%!${4'A8!&2z%!s4%9!$yz,!s:'7!&aU$C[!s7';!$zt,g02OR!$zG+C[Q>zQ>{QA=QA>!&]G~!&]G&C0Q@jO2!%:Q%!#MW~!#MW$AJQAKp+01k!#MC51!#MC~!#MCR!$rY12p!$rY5!u?$!#\A+h!#\A2g!#>L%UQ2fO3SC\!#BT$!-`\'fPO2SC^!wF$!%B1G@n!$ne&Q!&Yh:!#@r%\!#GaHA?!#MA4!$^U1A~QAT!#\:%!+lKTU!$/x-C!%gr6Q=VQAf!#M?>AV!#NC,!#M#65!#M#0!#PX+~!$`0&!#LI<1nO2SC!%ZCTh!uA7!#KV/_O!#LN?!%Y|4?!/z9?C!$$P,<uQ@q!#LN-T!+Z:%S!#LN%0!#LN,!#wV']!#=&'!%=_$!#5=+1_QC^!#G#%afF!&K,'Ca!sN$!#BR+6!#BR66!#BR0b!#BR;6!sW-!#BR-6!#BR?SO4QCb!#:9%7!#BR17!#B0+1j!%=b1j!$$64l!&K,_!&J^`A!'uJ$o!$#=2!&I#D!s+$!&Hw1M!w`%!&Hl<!#3h$XO2f7fM!&HsS\!#=p%!#=&G!'m49!sJ%!'mtA!&IsD!'n:L`3ZL!#B2$`i2a3ZL!sP%ai2b3RD!uG%b!s+$Vi2c3BR!s9%c!s+$!'n`nO!'n`7>!|,$c!'n`&V!%q&~!%q&R!'BE2p+!/O19!#;5+M!#;52LQ>1!#;$$!$9X'!'n`1CcO3SC!$NV$Ce!'n`0JQ9?!t:1!'Aj1SQ98p!/OuFQ9AQ8wf}!'Au+!t_%!#;f,>!#9#$9<Q2NQ9BQ2Q!0Fv&OOfxQ4B!-N%7!'nlBi2d2d!s>%di2e2b!s2%e!#Iw$i2f1l!%==$f!{4%2112R12f!sL$fi2g2b!t&%g!#JQ%!sS7fgfEfAf5f1O5Q5<!znhC!0_=7~O2SCf!zm'J!zm~!zmT!'v1,p+!0d^3!-w,-!zm+A!zm3@f~!#Z8$!zi9fO3SCg!zi%gOMf0O7f0i2h2HP!wj$hi2i3ms'!s3$iO:i2j3_H!$$A$j!y>%!#O_'1!#O_40!#56&2!sLCi2k4DPOS!s4$k!sTEl3_H6!s3$l!sS'1!tO?3!tuH4!tGEm3_H5!s3$m!sSEn3_H!|E%n!sSEo3_H!|x%o!sSEp3_H!}/%p!sSEq3_H!}&%q!vKCi2r3_H!s3%r!vRHS!sL?2!sy$s4ROO!sT%si2t3FR!s3%!/gJ$5i2u2H!#>D$ui2v2H!+&n$vi2w2fc!s2$wi2x1F!s1$xi2y2t!xj%yi2z2t!wU%zi2{2t!w4%{i2|2t!vk%|i2}3s4v!s3$}i2~2a!z~%~i302a!so$30i312a!so$31i322a!so$32i332a!so$33i342a!w;$34i352a!vr$35i362a!v1$36i372t!sJ%7i382t!sJ%8i392t!sJ%9i3:2ra!s2$:i3;2d!|m$3;!td$;i3<2dp!s8$<i3=4file!s4$=!sF$8i3>4rsa!uF$3>i3?2t!sT%?i3@2g!s2%@i3A3sp!t?%Ai3B2lo!s2$!w,%!'6@$9i3C3m!x;%3Ci3D4s0s!wZ$3Di3E1!wA$3Ei3F1k!s1$Fg02@Z!#5v?!#6z6!#64~!#640Q1SOFei3G4GZFW!u&$Gi3H4ZRI!yj$3Hi3I4ZRD!s4%Io").
Qed.

End Case.
