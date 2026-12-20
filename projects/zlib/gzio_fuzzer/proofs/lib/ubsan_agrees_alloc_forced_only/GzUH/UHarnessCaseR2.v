(* SPDX-License-Identifier: MIT *)

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.Contracts.Command Require Read.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Bytes ITree Nodes SysStep FP ZBridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzRead.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall GzOpenKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUH Require Import UHarnessDefs UHarnessKit.
Import ITree.Exc.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_UHarnessCaseR2 () := KReplay.lz_vm "#$A#C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only3GzR?GzReadContracts=gzungetc_stmt!t7mU6UImage5usegs!s~n5GzPcU9!s_$pc_uI47Corelib4Init9Datatypes3nat00I45stdpp9bitvector;definitions2bv00K!sh+7Numbers7BinNums1N02!sD=8positive!sKI3!tx<6option00I!tX=Z!sD/!sf24list00I!w'i2Gz6GzDefs4gzst00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!v#G1!{5~5rd_ok!vH25Peano2le!xZ/!yD72!sEA1!s~3Logic2eq00C56Stdlib6ZArith6BinInt1Z6modulo!yz>Z02!v/j4GzUH<UHarnessDefs6hworldK!yPA!tNk3Lib2FP4frm0!uI|5croom!wP83and!xQ>!uc%1!|U=prod0!u0k2Gz;Gz!zW,ownedC!#4<?7Z_to_bv!yc<3ad!siB;bv_unsigned!z2@3!u]y3gzf!t$y7mode_ok!t+y6api!t'm!}?7cells!|wn3Mem8bytes_at!v3m5GzRel8gz_!t&$!|;,5Lists7ListDef6Forall!#5O=2le!z?@1!s`>!uFn!#:i&zlen!|f=pow!xikSpec5Monad5implM!#3u<bool!#3uk3GzM9M!z0&P8run_op_p!uLu1MC!#;k;fstI!uElH:GzioDecode3gop!vIo!t&/;dec_op_body!~^|7at_joi!zA>sub!vw=snd!#3Am6MState2MS!s{n5Frame3mkR!#>9|TABLE!#BI<of_n!#5bk!tM52jt!#?B;!#I9&!#B%j6Common8PropExec7seg_romC:!uSm>!uS'CaseR25!s,$;hw_dp_bou!z1l!#3C,9implM_evt!z8n4Exec3!szq8StepFast;sf_evt_step!#<ToOps5gbi!w+l!#;2$Read8!#U%&!t~s4gre!{i=!#Ge$!#=m<3ltbK!#T<C1!#F^@D!#GI%_obligation_1K!#QW?5Instr5instr05!sRG;branch_cond0!t+B!#R]&4tree02!sSO1!#3TC1!#T%H6bv_eqbK!#QT:!sm<?!s<2>!s}$!sE+:fetch_wor!#PP=bool02!t0Z8is_ecallI!x1M!#W6B!#=l$C:d!s-$_any!~vw8sf_cong!y5<!upB>machine_result01I!snY=!sn'state!v;C3Sem2w0!|rA6bv_add!z:I4sex!#6ww<sf_!}>&pc!z=B1C!{a78eq_ind_r!#=&y6!vE$i!vkA9bv_!#T=$!#;8nStepD!#U>&_!#5j&!w{D3Sem5alu64!#61Galuop!#`=k!v]38alu!v_$!#7eM8!~%~gT!#?zr8evt_doneC4!#;Z%9micromega;ZifyClasses7rew_iff!sMB5mkrel!#<N24Znat5Nat2Z6inj_le!sH>9is_nonneg!t:69SatDivModCZ_mod!sP&!sW'!#=n:>pow_po!t#'!#`$74True!#V'=:pow!sf9!~I,:comparison!sp>7!sL%eI!uV5:ZM!vu,!s\$!xR$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula04!sh6=Ring!uA+7!sQ'0C!su;5eKind!#W/<uni!t\?4ki!#A>$!tXK!sQ77EnvRing5PExpr!vt8!sI22!t?D3Op2!t;G4!sIE!#Bj<!v<%1!v{<8B!um&C!z0@CZ!sT$Checker_sound!sXA=!sX0C!y`<4find!#;G76!#;G$!#PB~!s,$7c7_tail!{6F5!xCI3!sMI5!um89False_!{Y5!sE%5!sE$!#m>3!#4W-1!#8Xm3Arr9u8ro_rea!#>Cn3Mem2w!z5,!#ew$4List9nth_error!#X{<to_nat!#I-Y=ov!uE$!#gK$!tQ7:!#gG$_inv!sE7?!sE,!yQ$!#VijGzUH;!zb'Kit:zlen_cons1!#_D;6length!z|F8!#R;<eqb!xJn7ZBridgeBinr64!#r0'_lit!t4v6zr_litK!#4=?!#;y/!#7BD5Psatz06!sOK!#7J>3Pol!#9vE!sp&2!u>N!#93E7!|Q=eqb_eq!yNF3!#4V73not!#@V<eqb_neq!#NDIzext!#KO@:bv_extract!#qN=N!#V'L6BvBase@le!~d%_to_wor!#59r3zxb!syrAzext!v''!u3$!#LQy9b_add!#S$~load_goal!#M[M6!sRHmsiz!#;Pp!u/+?sf_install!u7$I!#QkC4core00K!sOJ!#^vI9bvmap_se!wex7sf_refl!#WB;trans!w~N3!tt{btgt!#<oz6zxb_wz!#EZ~!s,$<case_stmt_rd".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** Step (refuting branches on literals) until the pc is the literal [pc]. *)
Ltac run_until pc :=
  repeat lazymatch goal with
  | |- evt _ _ (MS _ _ (Z_to_bv 64 pc) _ _ _ _) => fail
  | |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => br_lit
  | _ => step
  end.

Set Default Proof Using "All".

Section CaseR.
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
Hypothesis LAWS : env_laws usegs addr env frame client.
Hypothesis L_fclient : forall c s s' m m' sp X a n,
  frame c s s' m m' sp X -> client c s sp a n -> (forall x, a <= x < a + n -> outside X x) ->
  agree_on m m' a n /\ client c s' sp a n.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis GBIND : forall A B (m : M St A) (f : A -> M St B), gbind gops m f = mbind m f.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.
Hypothesis VLA_OPEN : forall B i (k : list Z -> M St B) s Q ms A bs,
  bytes_at usegs (ms_mem ms) A (gz_bytes bs) -> vla_ok i bs -> implM usegs (k bs) s Q ms ->
  implM usegs (gbind gops (h_vla_open hops i) k) s Q ms.
Hypothesis VLA_CLOSE : forall B (k : unit -> M St B) s Q ms,
  implM usegs (k tt) s Q ms -> implM usegs (gbind gops (h_vla_close hops) k) s Q ms.
Local Notation G := (gzst ptr DS IS).
Local Notation gzf := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation owned := (owned dblocks iblocks).
Local Notation hworld := (hworld addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client).
Local Notation at_join := (at_join addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client).

Let igb := @UHarnessKit.igb St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let gz_room_mono := @UHarnessKit.gz_room_mono St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let join_gen := @UHarnessKit.join_gen St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let join_stop := @UHarnessKit.join_stop St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let gzf_after := @UHarnessKit.gzf_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hw_mode := @UHarnessKit.hw_mode St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hw_api := @UHarnessKit.hw_api St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let mode_after := @UHarnessKit.mode_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hroom_after := @UHarnessKit.hroom_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hw_call_pre := @UHarnessKit.hw_call_pre St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.

(** The read handle's file reads as empty (GzR/GzReadContracts' section variable). *)
Variable rd_eof : St -> Z -> Prop.

(** [case_stmt] given also that the read handle's file is empty ([rd_ok]). *)
Definition case_stmt_rd (cs : Z) : Prop :=
  forall (k : nat) (c : Cl) (s0st : St) (m00 : mem) (s : St) (m : mem) (lo : Z) (sp0 gp tp : word)
    (rsav : list word) (r : option G) (file dp b : Z) (d' : list Z)
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v s5v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  rd_ok rd_eof r s ->
  (k <= 1)%nat -> b mod 26 = cs ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (b :: d') -> frm0 fc ->
  croom k r ->
  implM usegs (run_op_p gops hops gfuel r (fst (dec_op_body cs d'))) s
    (at_join k c s0st m00 lo sp0 gp tp rsav
       (dp + zlen (b :: d') - zlen (snd (dec_op_body cs d'))) (snd (dec_op_body cs d')))
    (MS (mkR ra (wz (bv_unsigned sp0 + -192)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (dp + 1)) (wz dp) s4v s5v (wz (zlen (b :: d'))) (wz TABLE) (wz (Z.of_nat k))
             (wz (zlen d')) s10v s11v t3 t4 t5 t6)
        F (wz (jt cs)) fc None m (seg_rom usegs)).

(** The read handle's file is empty wherever [env] holds. *)
Hypothesis L_rd_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> rd_eof s fd.

Lemma case_of_rd : forall cs, case_stmt_rd cs ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cs.
Proof.
  intros cs H. intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v s5v
    s10v s11v t3 t4 t5 t6 F fc HK HB HW FRM ROOM.
  pose proof HW as (_ & _ & ENV & _).
  exact (H k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v s5v s10v s11v
           t3 t4 t5 t6 F fc (fun g _ _ => L_rd_env _ _ _ _ _ _ _ _ ENV) HK HB HW FRM ROOM).
Qed.

Lemma room_1 : forall (f : option G) (k : nat), croom k f -> gz_room f 1.
Proof.
  intros f k [H _]. eapply gz_room_mono; [| exact H].
  assert (0 <= 2 ^ 61) by (apply Z.pow_nonneg; lia). nia.
Qed.

(** The input lies below 2^47: UBSan's pointer checks on it ([p + 1 = 0]) never fire. *)
Lemma hw_dp_bound : forall c s0st m00 lo sp0 tp rsav s m (r : option G) file dp rest,
  hworld c s0st m00 lo sp0 tp rsav s m r file dp rest -> 0 < dp /\ dp + zlen rest <= 2 ^ 47.
Proof.
  intros until rest. intros (_ & _ & ENV & _ & _ & _ & _ & _ & _ & _ & DPOS & DLO & _ & LO & _ & SPB).
  pose proof LAWS as (_ & L_stk & _).
  pose proof (stk_lo_nonneg _ _ _ _ (L_stk _ _ _ _ _ _ _ ENV)) as LO0.
  pose proof (STK FGztell) as STK0.
  lia.
Qed.

(** Case 6, gzgetc(file), its result dropped. *)
Lemma case6_rd :
  gzgetc_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    rd_eof ->
  case_stmt_rd 6.
Proof.
  intros GZGETC.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v s5v s10v s11v
    t3 t4 t5 t6 F fc RDOK HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzgetc HW) as (ENV & GZF & STKB & AL).
  change (wz (jt 6)) with (wz 94064).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply igb; [eapply (GZGETC r file (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW) (room_1 _ _ ROOM));
               [ exact ENV | split; [split; [exact GZF | reflexivity] | exact RDOK]
               | exact STKB | exact AL | exact FRM ] |].
  intros [r' rr] s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & ANSWER).
  apply Read.take in ANSWER.
  destruct ANSWER as ((RES' & RNG' & STEP' & API') & RD' & _).
  subst ms'. cbn [fst snd] in ENV', RES', RNG', STEP', API', RD'.
  pose proof (gzf_after _ _ _ _ _ _ (r', rr) _ _ GZF RES' STEP') as GZF'. cbn [fst] in GZF'.
  replace (ret_pc (wz 94072)) with (wz 94072) by (apply bv_eq; vm_compute; reflexivity).
  cbv beta iota. rewrite GRET. apply implM_ret.
  step. apply evt_done.
  replace (dp + zlen (b :: d') - zlen d') with (dp + zlen [b]) by (unfold zlen; cbn [length]; lia).
  eapply join_gen; [exact HW | exact FRAME' | exact ENV' | exact GZF'
                   | exact (mode_after _ _ _ _ _ _ _ _ GZF GZF' STEP' (hw_mode _ _ _ _ _ _ _ _ _ _ _ _ _ HW))
                   | exact API' | exact FRM'
                   | exact (hroom_after _ _ _ _ _ _ _ _ _ GZF GZF' STEP' ltac:(lia) ROOM)].
Qed.

(** Case 20, gzgetc_(file): gzgetc's code at a second address. *)
Lemma case20_rd :
  gzgetc__stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    rd_eof ->
  case_stmt_rd 20.
Proof.
  intros GZGETC.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v s5v s10v s11v
    t3 t4 t5 t6 F fc RDOK HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzgetc_ HW) as (ENV & GZF & STKB & AL).
  change (wz (jt 20)) with (wz 94012).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply igb; [eapply (GZGETC r file (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW) (room_1 _ _ ROOM));
               [ exact ENV | split; [split; [exact GZF | reflexivity] | exact RDOK]
               | exact STKB | exact AL | exact FRM ] |].
  intros [r' rr] s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & ANSWER).
  apply Read.take in ANSWER.
  destruct ANSWER as ((RES' & RNG' & STEP' & API') & RD' & _).
  subst ms'. cbn [fst snd] in ENV', RES', RNG', STEP', API', RD'.
  pose proof (gzf_after _ _ _ _ _ _ (r', rr) _ _ GZF RES' STEP') as GZF'. cbn [fst] in GZF'.
  replace (ret_pc (wz 94020)) with (wz 94020) by (apply bv_eq; vm_compute; reflexivity).
  cbv beta iota. rewrite GRET. apply implM_ret.
  step. apply evt_done.
  replace (dp + zlen (b :: d') - zlen d') with (dp + zlen [b]) by (unfold zlen; cbn [length]; lia).
  eapply join_gen; [exact HW | exact FRAME' | exact ENV' | exact GZF'
                   | exact (mode_after _ _ _ _ _ _ _ _ GZF GZF' STEP' (hw_mode _ _ _ _ _ _ _ _ _ _ _ _ _ HW))
                   | exact API' | exact FRM'
                   | exact (hroom_after _ _ _ _ _ _ _ _ _ GZF GZF' STEP' ltac:(lia) ROOM)].
Qed.

(** Case 15, gzdirect(file), its result dropped. *)
Lemma case15_rd :
  gzdirect_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    rd_eof ->
  case_stmt_rd 15.
Proof.
  intros GZDIR.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v s5v s10v s11v
    t3 t4 t5 t6 F fc RDOK HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzdirect HW) as (ENV & GZF & STKB & AL).
  change (wz (jt 15)) with (wz 93892).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply igb; [eapply (GZDIR r file (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW));
               [ exact ENV | split; [split; [exact GZF | reflexivity] | exact RDOK]
               | exact STKB | exact AL | exact FRM ] |].
  intros [r' rr] s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & ANSWER).
  apply Read.take in ANSWER.
  destruct ANSWER as ((RES' & RNG' & STEP' & API') & RD' & _).
  subst ms'. cbn [fst snd] in ENV', RES', RNG', STEP', API', RD'.
  pose proof (gzf_after _ _ _ _ _ _ (r', rr) _ _ GZF RES' STEP') as GZF'. cbn [fst] in GZF'.
  replace (ret_pc (wz 93900)) with (wz 93900) by (apply bv_eq; vm_compute; reflexivity).
  cbv beta iota. rewrite GRET. apply implM_ret.
  step. apply evt_done.
  replace (dp + zlen (b :: d') - zlen d') with (dp + zlen [b]) by (unfold zlen; cbn [length]; lia).
  eapply join_gen; [exact HW | exact FRAME' | exact ENV' | exact GZF'
                   | exact (mode_after _ _ _ _ _ _ _ _ GZF GZF' STEP' (hw_mode _ _ _ _ _ _ _ _ _ _ _ _ _ HW))
                   | exact API' | exact FRM'
                   | exact (hroom_after _ _ _ _ _ _ _ _ _ GZF GZF' STEP'
                                       ltac:(split; [lia | apply Z.pow_nonneg; lia]) ROOM)].
Qed.

(** Case 7 from 0x16f78: gzungetc(c, file); a negative result ends the call. *)
Lemma c7_tail : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre rest : list Z) ch
    (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3v s4v s5v s6v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  gzungetc_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env
    frame rd_eof ->
  rd_ok rd_eof r s ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) -> frm0 fc ->
  croom k r -> 0 <= ch < 256 ->
  implM usegs (gbind gops (gzungetc gops gfuel ch r) (fun x => match x with (f, rr) => gret gops (f, rr <? 0) end))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest)
    (MS (mkR ra (wz (bv_unsigned sp0 + -192)) gp tp t0 t1 t2 sp0 (wz file) (wz ch) a1 a2 a3 a4 a5 a6 a7
             (wz (dp + zlen pre)) s3v s4v s5v s6v (wz TABLE) (wz (Z.of_nat k)) (wz (zlen rest)) s10v s11v
             t3 t4 t5 t6)
        F (wz 0x17080) fc None m (seg_rom usegs)).
Proof.
  intros until fc. intros GZUNG RDOK HW FRM ROOM HCH.
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzungetc HW) as (ENV & GZF & STKB & AL).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply igb; [eapply (GZUNG r file ch ltac:(unfold in_int; lia) (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW)
                         (gz_room_mono r (Z.of_nat k * 2 ^ 61 + 2 ^ 32) 0
                            ltac:(assert (0 <= 2 ^ 61) by (apply Z.pow_nonneg; lia); nia) (proj1 ROOM))
                         (croom_low _ _ ROOM));
               [ exact ENV | split; [rewrite gzw_small by lia; reflexivity |
                                     split; [split; [exact GZF | reflexivity] | exact RDOK]]
               | exact STKB | exact AL | exact FRM ] |].
  intros [r' rr] s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & ANSWER).
  apply Read.take in ANSWER.
  destruct ANSWER as ((RES' & RNG' & STEP' & API') & RD' & _).
  subst ms'. cbn [fst snd] in ENV', RES', RNG', STEP', API', RD'.
  pose proof (gzf_after _ _ _ _ _ _ (r', rr) _ _ GZF RES' STEP') as GZF'. cbn [fst] in GZF'.
  pose proof (mode_after _ _ _ _ _ _ _ _ GZF GZF' STEP' (hw_mode _ _ _ _ _ _ _ _ _ _ _ _ _ HW)) as MOK'.
  pose proof (hroom_after _ _ _ _ _ _ _ _ _ GZF GZF' STEP' ltac:(split; [lia | apply Z.pow_nonneg; lia]) ROOM)
    as ROOM'.
  destruct RES' as [A0 _]. cbn [snd] in A0. subst a0'.
  replace (ret_pc (wz 94344)) with (wz 94344) by (apply bv_eq; vm_compute; reflexivity).
  cbv beta iota. rewrite GRET. apply implM_ret.
  step. if_cases K; zify_cond K.
  - apply (proj2 (gzw_sign rr RNG')) in K.
    replace (rr <? 0) with true by (symmetry; apply Z.ltb_lt; exact K).
    run_until 95376. apply evt_done.
    eapply (join_stop k c s0st m00 lo sp0 gp tp rsav s m r file dp pre rest s' m' r' file);
      [exact HW | exact FRAME' | exact ENV' | exact GZF' | exact MOK' | exact API' | exact FRM' | exact ROOM'].
  - pose proof (proj1 (gzw_sign rr RNG') K) as K'.
    replace (rr <? 0) with false by (symmetry; apply Z.ltb_ge; exact K').
    run_until 95336. apply evt_done.
    eapply (join_gen k c s0st m00 lo sp0 gp tp rsav s m r file dp pre rest s' m' r' file);
      [exact HW | exact FRAME' | exact ENV' | exact GZF' | exact MOK' | exact API' | exact FRM' | exact ROOM'].
Qed.

(** Case 7, gzungetc(c, file): [c] the operand byte, or 99. *)
Lemma case7_rd :
  gzungetc_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env
    frame rd_eof ->
  case_stmt_rd 7.
Proof.
  ltac2:(KReplay.run1z (kr_t_UHarnessCaseR2 ()) [] "#-Xsp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g0000g001YS10p,2Stp,3ptrp,2DSp,2ISp,2Clp,4gopsp,5gfuelg0031p,8stack_ofp,4addrp,3zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&7dblocksp,7i!s0'3envp,5framep,6rd_eofOFg004LS11!t\&2Stg004kS12g005NS13g005lS14Q!s%1g006QS15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g0076S1=Q12Q13Q!sP%>O1S1?O1S1@pB1000S1A!tP$Q1Ag007XS1BQ1<!s%%g0086S1CQ1<O1Q1=g008V!vq3O3O1S1DQ1B!s%'CQ1BO1!sl+!s%Vg009nQ!u}$:ZS1E!ut$!ul&FO1S1GQ1<O2!uP'!up$HO1S1Ig00;?!xi:!wF&fJfQO7g00<`S1JfVg00=:S1Kg00=YS1LO1O2g00>8S1MQ1Bg00>RS1NfIg00?2S1O!t\$E!s+'!te&PO1S1Q!s2%RO2Q1O!sD$!sG,SO1S1TO3g00?PS1U!z^@!z?%8GZ_STACK!zJvclientfWfVfUfRfQfOfNfTfSfMfLfKg00A0S1VQ1BfJfIO3OOg00APf4O1g00Bc!u/3fZfOO5f2Q!uO~!uOPZfYfXfUfT!uS$WfVfPfOfNQ!uJ%MfLO3S1W!uM$DBS1X!sn%f[fZfYg00D]S1Yg00E=S1Z!uC%Q1BO2O1S1[fUfSfVO7Q1X!tG'!s_$XfYfWfUQ1YQ1Z!{t%!sX%\!sR&!t1&XfWg00E]S1]!vF5!uY5fQO6g00G9S1^Q1;g00G_S1_g00H<S1`Q1;fUO2S1ag00HfS1b!#3<1Q!z[%cO1S1dO1!zM%eO1S1fO2O2S1g!uE+g00IDS1hQ!#6>;!#5rifXfWfPfQOB!tD%J^S1i!yk4QO4!sE%L<S1j!sE=MYS1kfWfUfRO3!s9%O9S1lQ10fWfOg00PQS1m!xk&NfMO3S1nO1!sf'QjS1o!#4m&Xg00RKS1pg00RgS1qf0O2S1rg00SES1sf0Q!~b&4Q1:!vl%tO1S1u!vl%vi201xpB0120S1wQ1n!tb$!zY,[fXQ1g!te$SaS1x!tD$nO2S1yO5Q1XQ1sQ1qfOO2!s3$pQ1_fOQ1yO2fV!s:&sQ1yg00U7S1z!t\'!#3n%{!#4%,S!s9%|O1S1}O2S1~!sz-Q1_fV!}B-!#4c%4!s%=t!yS%!s$1S20O2Q1a!t$&M!uD$NQ1a!st$8O1S21O2Q1qO3!tF$aQ1zQ!tt0EQ1FO1S22O1S23O1S24O1S25O2S26O2!s$?g00UTS27!#:a%0!}-$Dg00VlS28O2S29g00WLS2:g00XjS2;!sQ$O1!{@6!#>S$4h!#>Z,fRg00Z>S2<g00Z[S2=!#:}&g00\7S2>Q1TfNO2S2?O3O9fYg00]YS2@!#5\~!#5\L]f\f[fZ!#85%TfSg00_:S2AQ1_fPQ!z:&!{|$OfNO3S2BO2S2CO2!sB%g00_WS2DQ!uo,Q2?O3S2EO2O2Q2EOMg00`4S2Fg00aIS2GfMQ1^Q1;!yy$`Q1;!zt%fO2O2!tS$LfKfJfV!sL%fQO2S2HfIfHfGfFfEfDfCfB!si+fP!y@$5O1!t?$!sZ%PO2S2IfAf@!sN&2CO2S2JQ!#5w&b^O2S2K!s6+d=S2Lf]O1!si'!uU%!x$%MO2f?f>f=f<f;f:OOf9!s_,]Q1TO1O2S2Nf8g00f9S2OQ1<O1S2PfXg00f[S2QQ10O1O7O7f0!#85%!wA$Q1[fWfUfX!#8{0^f]f[f\fZfXQ!#8k0^f[fZQ!#8fITO6!w13XO2S2R!w4&S2SfVfY!t-$Q!#7{~!#7{&[fZfSfTOB!t?$!#7v4TO4!s@$j!s@<kfZfXfUO3!s4$lQ10fZfRQ!#7b'QfPO3S2T!#7b%Q!#7]%wQ2T!#6d1^f[Q2SfR!{K&2TO2S2U!#6_-R!#6_-RQ2UO2fY!#6_'2UQ!#6,3Y!#6,020O2Q2R!#5P12RQ!#5H/2RQ!#4uB!y2/_f^f\!y6$Y!y22_!yh%!y2IU!y25YO2S2V!y2+WfWfZ!y2~!y22\f[fTfU!y2<U!y2<!s@'kf[fYfV!y2/[fS!y2,RfQO3S2X!y25X!y22_f\Q2WfS!y2'!|D$Y!y2/S!y2/SQ2YO2fZ!y2,Y!y25Z!y27V!y23V!y22V!y2BQ!#:z,29Q2:Q!#:`RVQ2<!#7e/>Q1TfRO2S2ZO3O9f]Q!#:L~!#:LNaf`!{e$[!#I4%WQ!#:G$T!#:G/SfRO3O2S2[!#:D&Q!#:?1ZO3S2\!v]%\OMQ2FQ2GfQ!{v3Z!#:5+YfX!#J>$fZ!#9Y%UO2!#Ly$fJ!#::&!#:2+T!#:25TO2fEfD!#:/&[O2Q!#9w&Q2Lfa!#9r3R!tH$CfBfAf@f?f>OOf=Q2Nf<Q2Pf\Q!#9K1!~}&af`f^f_f]f[!~}2bf_f^!~}KX!~}5\O2S2]!~}+^fZf]!~}~!~}2_f^fWfX!~}<X!~}<!s@'kf^f\fY!~}/^fV!~},UfTO3S2_!~}5_!~}2bf_Q2!sb$!yt%_O2S2`!~}/V!~}/VQ2`O2f]!~},`!~}5]!~}7]!~}3]!~}2]!~}C!xl+cf`f_!xlKY!xl5]O2S2a!xl+bf[f^!xl~!xl2`f_fXfY!xl<Y!xl<!s@'k!{z$Z!xl/_fW!xl,VfUO3S2c!xl5c!xl2cf`Q2bfW!xl'cO2S2d!xl/W!xl/WQ2dO2f^!xl,d!xl5^!xl7!#MI22a!xl2a!xl@!#8idZ!#8i7VO2S2eO3O9fa!#8i~!#8iOefdfc!#59$!#H$%!#8i$X!#8i/WfVO3S2fO2S2g!#8l:eO3S2h!v`%h!#8l'U!{w3^!#8l+]f\fTfSfRf^!#8;%YO2fQ!#9$%!#8t%!#8l+X!#8l5XO2fIfH!#8^&g!#8l1e!#8l3!wL$iO2!#M'-OOfAQ2Nf@Q2Pf`Q!#K<6efbfa!~eK[!~e5_!ul/`!~_~!~_2cfbf[f\!~_<\!~_<!s@'kfbf`f]!~_/bfZ!~_,YfXO3S2j!~_5j!~_2ffc!v53`O2S2k!v8'Z!yo'jO2S2l!~y/Z!~y/ZQ2lO2fa!~y,l!~y5a!~y7k!~y3k!~y2k!~yA!w|~!w|/dfcf\f]!w|<]!w|<!s@'kfcfaf^!w|/cf[!w|,ZfYO3S2m!w|5m!w|2gfd!w|3aO2S2n!w|'[!w|'mO2S2o!w|/[!w|/[Q2oO2fb!w|,o!w|5b!w|7n!w|3n!w|2n!w|>!#7ud^!#7u7ZO2S2pO3O9fe!#7u~!#7uOifhfgff!~U$af`f_!#7u%\!#7u/[fZ!#I`$q!#7r:pO3S2r!v]%r!#7r'Y!xw3b!#5++af`fXfWfVfb!#7A%]!#],%SfR!#7z&!#7r+\!#7r5\!#J9$!#7d&q!#7r1i!#7r3Z!tH$!#Jh,OOfEQ2NfDQ2Pfd!#7o0!}o~!}o,ffef^f_!}o<`!}o<!s@'kfffdfa!}o/ff^!}o,]f\O3S2s!}o5s!}o2jfg!wv3dO2S2t!wy'^!xj'sO2S2u!}o/^!}o/^Q2uO2fe!}o,u!}o5e!}o7t!}o3t!}o2t!}o?!va9a!va<!s@'kfgfefb!va/gf_!va,^f]O3S2v!va5v!va2kfh!va3eO2S2w!va'_!va'vO2S2x!va/_!va/_Q2xO2ff!va,x!va5f!va7w!va3w!va2w!va<!#5Pdb!#5P7^O2S2yO3O9fi!#5P~!#5POmflfkfjfg!}:$dfc!#5P%`!#5P/_f^!#5P$z!#5P:yO3S2{!v]%{!#5P']!xu3f!#5P+efd!#l|%f!#4w%a!#XH%!#m4'fR!#5P+`!#5P5`!#Fu$!#5B&z!#5P1m!#5P3^!tH$!#GL,OOfIQ2NfHQ2Pfh!#5P2!|T5c!|T<d!|T+jfhfe!|T/jfb!|T,af`O3S2|!|T5|!|T2nfk!v]3hO2S2}!v`'b!wQ'|O2S2~!|T/b!|T/bQ2~O2fi!|T,~!|T5i!|T7}!|T3}!|T2}!|T=!vE9e!vE+kfiff!vE/kfc!vE,bfaO3S30!vE430!vE2ofl!vE3iO2S31!vE'c!vE&30O2S32!vE/c!vE/cQ32O2fj!vE+32!vE5j!vE631!vE231!vE131!vE:!#3qdf!#3q7bO2S33O3O9fm!#3q~!#3qOqfpfofnfkfj!#BO$!#3q%d!#3q/cfbO3O2S34!#3q933O3S35!v]$35!#3q'a!xs3j!#3q+ifh!#fI%j!#3@%e!#SM%!#fY'!#xN&!t_&!#3q3d!#Bt$!sK&!tk$!#3q-q!#3q3b!tH$!#CK,OOfMQ2NfLQ2Pfl!#3q2!|85g!|8+nflfi!|8/nff!|8,efdO3S36!|856!|82rfo!vC3lO2S37!vF'f!|8'6O2S38!|8/f!|8/fQ38O2fm!|8,8!|85m!|877!|837!|827!|8;!v%%ofmfj!v%/ofg!v%,ffeO3S39!v%59!v%2sfp!v%3mO2S3:!v%'g!v%'9O2S3;!v%/g!v%/gQ3;O2fn!v%,;!v%5n!v%7:!v%3:!v%2:!v%8!#39dj!#397fO2S3<O3O9fq!#39~!#39Ouftfsfrfofn!#@8$!#39%h!#39/gff!#39$=!#39:<O3S3>!v]$3>!#39'e!xq3n!#39+mfl!#`q%n!~`&i!#Nl%!#a%'!#qR&!t_&!#393h!#@]$!#39&=!#391u!#393!tH%!#A4,OOfQQ2NfPQ2Pfp!#392kfqfofl!{t/rfj!{t,ifhO3S3?!{t5?!{t2vfs!v%3pO2S3@!v+'j!{t'?O2S3A!{t/j!{t/jQ3AO2fq!{t,A!{t5q!{t7@!{t3@!{t2@!{t9!uq+sfk!uq,jfiO3S3B!uq5B!uq2wft!uq3qO2S3C!uq'k!uq'BO2S3D!uq/k!uq/kQ3DO2fr!uq,D!uq5r!uq7C!uq3C!uq2C!uq6!~een!~e8jO2S3E!~e$u!~e~!~eQyfxfwfv!~i$qfpfo!~e&l!~e0kfj!~e%F!~e;EO3S3G!v]$3G!~e+i!xo3r!~e,qfp!#[a%r!~4&m!#L%%!#[q'!#kK&!t_&!~e4l!#?Q$!~e'F!~e2y!~e4j!tH$!#@$,OOfUQ2NfTQ2Pft!~e3!{d$ufm!{d,lfkO3!{a4!sB%mflO3S3H!{m2zfw!u|3tO2S3I!v#'n!{m'HO2S3J!{m/n!{m/nQ3JO2fu!{m,J!{m5u!{m7I!{m3I!{m2I!{m7!uX5nfmO3S3K!uX2{fx!uX3uO2S3L!uX'o!uX'KO2S3M!uX/o!uX/oQ3MO2fv!uX,M!uX5v!uX7L!uX3L!uX2L!uX4!~Eer!~E8nO2S3N!~E$y!~E~!~EQ}f|f{fz!~I$uftfs!~E&p!~E0ofn!~E%O!~E;NO3S3P!v]$3P!~E+m!xm3v!~E,uft!#XV%v!}l&q!#JU%!#Xf'!#ev&!t_&!~E4p!#>]$!~E'O!~E2}!~E4n!tH$!#?4,OOfYQ2NfXQ2Pfx!~E3!{K1pfoO3!{H2~f{!uY3xO2S3Q!u\'r!vf0qfp!vf%R!{Q/r!{Q/rQ3RO2fy!{Q,R!{Q5y!{Q7Q!{Q3Q!{Q2Q!{Q5!uB-p+01@f|!uE3yO2S3S!uE's!uE0rfq!uE%T!uE/s!uE/sQ3TO2fz!uE,T!uE5z!uE7S!uE3S!uE2S!uE2!}nev!}n8rO2S3U!}n$}!}n~!}nPp+01Bp+01A!w}%~!}{$yfxfw!}w&t!wp0sfr!wp%V!}w;UO3S3W!vf$3W!}w+q!x}3z!}w,yfx!#V\%z!}F&u!#I;%!#Vl'!#bE&!t_&!}w4t!#=o$!}w'V!}w1!u[$!}z4r!tK$!#>I,OOf]Q2Nf\Q2Pf|!$%I2!vO/f~!uE3{!uE,u!vO0tfsO3O!#]O/v!{>/v!sT0uft!v}%XO2f}!{R,X!{R5}!{R6!tZ%|O2S3Y!{\3Y!{\2Y!{\3!tn+w!tn/w!tn0vfu!tn%ZO2f~!tn,Z!tn5~!tn<}O2S3[!tn3[!tn2[!tn0!}Jez!}J8vO2S3\O3O9!xG$!}M~!}MTFp+01Ep+01Dp+01C!}W'}f|f{!}S&x!wd0wfv!wd%]O!}S:\O3S3^!}S%^!}S+u!{43~!{4,}f|!#Tv%!{Z&fy!#H%%!#U-'!#`#&!t_&!}S4x!#<}$!}S']!}S5F!}S4v!tK$!#=W,OOfaQ2Nf`Q2Pp+01A!#<R2!zy$y!zy/z!v;0yfx!v;%_O2!~o%!z|+_!z|4!#5m$!{#:!tM$O2S3`!{&3`!{&2`!{&1!th+{!th0zfy!th%a!th%C!th,a!th8C!th?BO2S3b!th3b!th2b!th-!|je~!|j8zO2S3c!|j'F!|j~!|jTJp+01Ip+01Hp+01G!|t1!#;W,!|v&|!ww0{fz!ww%d!|v;cO3S3e!|v%e!|v+y!|v2!x[+!|y$!tH,!#S8$!sD$!|Q&}!#Ff%!#SK'!#]p&!tk&!}&4|!#<0$!}&'d!}&5J!}&4z!}&$!#<b,OOfeQ2Nfd!}&&E!}&3!{3$}!v:0|f{O3!uE'E!{0+!sI/}f|O3O2!{A8F!{A?EO2S3f!{A3f!{A2f!{A/!tL5~f}!tL<G!tL?FO2S3g!tL3g!tL2g!tL+!|ed!xo%!|h7~O2S3h!|h'J!|h~!|hTNp+01Mp+01!y|$Kp!|r0!#:r,!|h%p+01A!wf/p!#;+$!|n%i!|n;hO3S3j!|n%j!|n+}!|n6G!|n0!tN%!#Qa$!sD$!sX%p!#66$!#]B'!|y&!su+!tt&!|t3!s=$!#;T$!|w'i!|w5N!|w4~!|w$!#<-,OOfiQ2Nfh!|w&I!#:{5!vA1!#4L$!{/<J!{/?IO2S3!$C\23!$C\13!$C\+g00h:p+01!tj$Op!xT'!xJ$Jp!xO0!xh,!xY/!u,+!#6]$O3S3lfgO>!}U'q!sM$O2!u:%!sZ&!ug$3l!|Y%6!tW&ig!|beG!|b7!tl$O2S3mO3O9S3n!u]$!|h~!|hTRp+01Qp!wN0!|r,!#:p,!|h,E!yM3!#;&$!|k%o!|k;mO3S3p!|k%pOMS3q!#4y1!v;'3qO6!}1%p+01B!}46K!}40!tr,!#P|&!sJ$!|[,F!#EG%!#Q:'!#Zq&!uF,!}:7E!#;d$!}:'o!}:5R!}:3!u~%2O2!#<A-OO!#\W+!%#d'E!%5v,!s2722O1S3r!%#g%3s!%#r'3!%$1/S3uO2S3vfl!~B&M!~B,!wA%!%3u~!%3uNp!z&5!~4,!x1,!~f,!#8,,!z$,Ef0O3OO!#iY$!sV+G!#i_'!sU$f1!#ib&!#^`/!sP$f2!#^c$!~p'I!{23Hf3!#?P+PO2!#5|5If4!#5y0!#3r&K!#3r-K!s]3Jf5!t$%!#3~+kCS3w!{e$!#=keN!#=k76O2S3x!#=k&U!#4%~!#4%RYp+01Xp+01Wp+01Vp+01Sp!#4B5!#4%+L!vs3Kf6!#3~$y!#3~:xO3S3z!#3~$zOM!#3b-I!#3b5R!#3b'S3{!tV1!#?W1R!#31+MO2S3|p!#S`4!#^C0}!#3}/L!#3}-S3}!su,LO2S3~f|!#f<'!uT$!#4'1YO1O2S40!#>B/!yo$!#5=+fuOOftQ3vfs!~~&T!#>B,3i212DBpB1121i224DLEN!s4$2i233DLO!s3$3i244DRNG!s4$4i254DATA!s4$5i262HW!s2$6!ul$!#3v~!#3vR!#:u;!#Nb+!#E/+!#Dx,!#:x,Q1Y!y^$!#3|0!s\$F!#3|/E!sP-!#4&8F!sH-!#40,H!{93G!sN-!#46%O!#467H!sO/!#4<4J!#4<-J!#4s3!t41!#4B+lWS41!#4B3g00n7S42!#4GC!%9V$Q1BO2S43!s`%oMS44!#5%E!#4z$!{}$!#;N$dO1O1S45O1S4!yu$MO8Q43!t2+!sz'Q29O2f0g010g!tpE29g012<S47Q1DQ28f1g012\f0Q1qO2O4O7i272x0i281fi291rn2001127000120128129!%@M%48!#6X$T!#6X~!#6XR!#6S1Up!#Co9N!#6X+!#:M4!y7/S49O2S4:!v@$!s?+MO6!#6H%H!#6H5Q!#6H+4;!tF1!#Nt1QQ3~p!#66>!#rV,!tz&!#68,4<!#68+KO2S4=f{!#lb&Q!u-%>!#6;2X!#6;$?!s}'qO2S4@!#Nh-OOfsQ3vfr!#67%S!#67&g0139S4AQ1H!zh-4!#C_3!s8/!s25!sM+eO1S4B!#CX,4CO1!s$AS4Dg013\S4EQ1HQ4DO2O3S4Fg014OS4Gg015;S4HQ4AQ1G!ts'cO1S4IO1S4JQ4E!s?&!t;$2O3!sQ'q!sA-B!sA-3Q1QO1S4K!#FA,!s%$4I!tf/LQ4EQ4KQ4L!ta%MO4S4N!sZ$6O1S4OQ2Fg015mS4PQ1<Q!s+@g016Z!%?-$4Qg017GS4RQ1<ftO2Q4QO4Q!s5%~O2S4S!s8-p!#Zs%4T!su'Q!s?%Q2K!sa&S4U!sT/PO2S4V!tQ1!sZ'4=!t=0p!#O8%4W!sO2fx!t&+XO4!sU/HO2S4Y!u]7!sa'|!sa+Z!tD&3!uL$[!t[4@!sP+\!t1/GO2S4]!t'9z!sY+^!sW,AO2S4_!sQ3v!sQ+`O4!u;$2P!wk=!s\'}!s\+a!t/,QO2S4b!u64?!sR&!u3/OO2S4c!t&9{!t&+d!sW,BO2S4e!sQ3w!sQ+fO4S4g!t1'Q4;O2!u6>Q4<!xP4DO2S4h!t03y!t0+i!sS/FO2S4j!t&:>!t&4@O2S4k!t&3u!t&+l!wA%O4fsQ28!{o%7iS4mQ1;Q4@Q4@O3S4n!#Pa9E!#4164Q23O1S4o!}_'p!#3\6qO2S4r!s~4!t+'3tO1S4sO1S4!#Q:'S4uO2S4vn010!s#$20000S4w!#664O7g018VS4xQ1=Q1IO1S4y!us$IQ4!va$zO2Q1MQ4yg0190S4{Q10Q3!zR$zO3dS4|Q4xQ28g01:2S4}O2S4~Q1M!s9&RS50Q4FO1Q4}O3dS51Q!t:&Zg01;RS52!#?}$53O1S5!wX$53Q47Q!s?$Q4NQ4OO4O2S55!tX%54g01<>S56!s~%55!s~$7g01<oS5!wb&>LS59g01?TS5:Q2F!|?=!s+%lQ4k!y%&jQ!#46$b!yS4[!sH&hQ4i!|<1IO2S5;!sW1!}-&Q3|O2Q!~x%YQ4g!}xG!#67$S5<!t0,RO2S5=!{040!}q-!#6&'ZQ4WQ!#5G-Q3{!||A3!#35&Q4TQ4^O4Q!#4g9!#LG-!#OW,!#F60!sr+_Q!#4b&O4ftf0!#L`72i2:1ypB012:!|j%Q!|e'g01@[S5>O3g01A@S5?Q1;Q3vg01AeS5@Q4K!sO$MO3O3S5AQ!sG'!#?O&OO2S5BO3S5C!{t-101Q4wg01BPS5DQ4nQ3uQ4qQ4uQ4OQ4KQ4M!zd$BQ!}5$5E!s4'uO2S5FO9O4Q4nQ28!{a%f0O2S5G!{[%Q4nf0O3S5HQ28Q5HQ!#VJ6!#I%F43!sP$!#HqM!#H\$QO8Q!#F~&X!#F~~!#F~R\p+01[p+01Zp!#Vg&!#G0+Tp!#Vg'!#F~+O!z#3N!#F~/5!},$J!#DX$5K!#G%-S5L!~TFX!|7$QO4Q5;Q!#?d0TO2S5M!{j>p!#;k%5NO2S5O!{X&]Q4Z!~y1LO2S5P!}3:_!~G&!t$4PO2S5!~R$SQ!#?<0KO2S5!#A{&5<!}g'S5UO4O4S5V!#3cBe!tB&W!sz,UO2S5X!~I9!#Hj$\O1O2S5Y!#>h5SO2S5Z!t54!#6M$S5[Q4jQ4dO4S5\O4S5]!#3O0!#Kb,U!#Kb+5^O2S5_!u8:!sf0!y>&!#KB&S5`O2S5a!#=P&5bQ4YQ4a!u$/JO2S5c!s}?5I!#4t,!#8=$S5d!#4w$S5efw!#4W$f1Q4rQ!#<X35ffv!#5?%W!#Zy0;1KpB112;f1!#35'g01D1S5gO3g01DQS5h!#:a$DoS5iQ5>g01FMS5jQ13!#JO$5kQ4AQ5kQ46Q4E!s/%O2O3S5lO2S5mO2!u?$MQ1<f!#\x&46O2S5nO3i2<1bpB012<S5oQ!t;$!wR-qQ5m!uq$5oQ4xQ1<Q5nO2!ws2Q4@O2S5p!sR&g01G5S5q!sd+6g01HZS5rg01IBS5sQ5>Q5@Q5k!vz$l!#7T$tg01InS5u!sD$k!s>%6!u-%Q5tQ5nQ1<eO3Q!#XH$5LQ!w?$4r!v{5Q!#O`8!#OK4!#Ba3!s%/45!#BW,5v!#Bj35w!s95xQ!#OV$5x!wH%yg01KNS5zQ5s!#OQ,4!%mB$5{O1S5|!#O6+!sy$!#OQ8!tO$2O3Q5lO4S5}Q4O!#5$+!~D/5]Q!|825b!{3&5nO2S5~!{e%5cQ!{%'!$U\+!%pH:EQ!#Ee760O2S61!{E7S62Q4xQ!#Dm'5yO2S63!#Dm&Q!#Dh$4rO2Q63O3dQ!#DU&Q50Q5y!#DP&Q4xQ!#D54!uu$O4O2S64!#D5&Q56!s^%64O3dg01L:S65!{5$<Q59Q!#C~Gi!~=$Q!v=%4UO4Q!#5^+!~w'5!#Q~&!#3N$!#3P-MO2S66!wC1W!#7r2QO2O2S67!#7o$5PQ5\!#D3F!#:8$S68!t=,VO2S69!sJ-!#7N3]!#v/%!#7K%!#:`'5Q!#::&S6:!#DE'!#7&4!%oZ+!#D_@!#6|-!%oQ/!#Mp/f!yE$;Q5<O4Q!#:S'!sq9!#>#0O!#>#+S6<O2S6=O2S6>!#E}1!{5&xQ61fw!zR&X!#E20=1tpB012=!#3Z$f0O5g01MWS6?!#3]%62g01O0S6@Q!#uK$\Q1KQ!&/x$Q1p!#;H+!#9\,6Ag01OWS6BQ11!u0$JQ2LQ1pg01P<S6C!sn%!sa,!#Dp$!#<;,!t2'!s{'!sH&!t1-DO<ftO4S6EQ!t=$P^S6F!xS&Q1pQ1q!xc/S6Gg01QCS6H!w[&RO2S6I!sP%p!#v7&!s]$!sA%J!s4'Np!#pH$RO2O2!&5v$!&5|%6Kg01R4S6LQ1{Q25O2S6M!#iD$Q1{O2S6N!tX'5O!#j,$qQ26!sl'S6O!s/'P!t;'!s\$Qg01R\S6Rg01S8S6S!t,%f1O3pB0000i2>2Ha!x#$>S6TQ6QQ6R!t9'6!tt-!sF$UQ!to%1}O2S6VQ!td+1}!td+1~!td,W!s/'X!t#&!tO%1}!tO,!tI'Y!tI0!sk,!tI'Zf1Q4xg01S\g01TB!uZ'O2Q6NeS6[O1S6\Q6Wf4Q!s3%]Q6O!xX$BQ1Yg01TcS6^O1Q1CQ6^O1g01UOS6_Q1Bg01UmS6`Q1Bf2O2S6af1g01VKS6b!|'%4S6cg01ViS6d!s8$g01WGS6eg01WkS6f!s;'XVS6gg01Y5S6hQ6hg01YUS6ig01Z5S6j!t<%Z`S6k!s1%[CS6l!tr$!xc$mQ!s4&4!z]+nO3S6og01[fS6pg01\MS6qQ1BQ!s<$]0S6r!sY$qO2S6sO3O4g01]SS6tO7g01^3Q!tn&Q6iO2S6ug01^Uf0f2!#Mn$Q5g!#8:$28g01_Gf0f2O2Q5g!#8=$`3!t+%f1O3O4S6vi2?4__ffpB212?i2@8__varmap!s8$@i2A5__wit!s5$Ai2B4__x1!xX$Bi2C4__x2!s4$C!wf'!$5I$_f0f!ui$wQ2AQ6w!#nQ$3!xq$!#wP$Cf0!#4p2X!#Kq-p+01YO2i2D7__arith!tR$Di2E7__sat11!s7$Ei2F6!s7$9!s6$Fi2G!s6%8!s6$G!s<'H!s]&0!s7$H!sc'I!s=&2!s7$Ii2J4cstr!s4$Ji2K3HK!sX%K!uR&5JQ5KO3g01`RS6!u8%!#7{%!#6p$yQ1B!#Qt~!#Qt1S!#Qt,Z!#Qt~!#QtR^p+01]p!#Q~/!#r06Tf0!#Q>+!#?gE^Q4T!#?g%T!#?g$!#=w+!#;n&67!#Q['5<!#?g0NO2S6z!sW0!#>o&!#?g+R!#=,$\O4Q66Q6:!#?dF!#AL$S6{!t:,WO2S6|!#=U8!#:#$^!#?d1!#B%&5W!#As2!#?a5W!#?aUQ!#?a65~Q5[!#BH$!sg?!}e1P!#]Y9!#Qr$!#?N%yQ61fx!#?N%Y!$BX-i2L1zpB012Lg01`nS6}!yG6!#XG+!yQ8p!$0:5Q6<!th'!|1&!$GX1!$B41!$[Q6BQ5!sx$!$Q^%6>!$[a&!$,k&p+01^fvf:frfqQ!#A>']!#A>6]!#A>0~Q!#A93Q!#A4$]!sW-!#A4-]!#A476DO<fuO4Q6~Q!#@t$^!#@t1!ys$Q!#@l$QQ!$22$!#@i&QO2Q!#@^1S!#@^5Q6MQ6PQ6TQ6UQ6VQ6XQ6YQ6ZQ6\Q6WQ!#=1%YQ!#<~-Q!#<Z%Q!#<P+bWS70!#:[+gQ6h!s%$iQ6e!s=9jQ1BQ6sg01c;S71Q!#;`$46O2S72O4Q6tO7!scA72g01cbS73!sc&1uO2S74!sc&O7Q6uQ6v!#;B$!#;6$!#;,$!$If&q!t=$Q1sQ46!sc$O2f!#8Z$D!#94$!#9Q$!#9]-!#9R-!#9G$!#9?$!#98$O^Q2AQ6yQ1qO2f0O6i2M1!sT%MO4OBi2N3sf!s_%N!|%$;!#XB'Q4}O3g01dIS75!#dQ~!#dQ7P!#9[,W!#9[~!#9[R!#3'6!~y8!#dQ+N!#4w2M!#dQ/7!xb$!$+N3!#:5Cf!#a^&Q4Y!#Rv%Z!#6L=!tX$!#645!#O[25[Q5O!#Rf%!#_g'a!#p`+!#:6:5Q!#R%+!#9p7[!#9p1=Q5U!#9b=T!#9bUN!#RE7!#S[$Q!#r[2!sg176!sX-!#qQ&O4O4fvQ4vfu!#9H%V!#ac-Q6!#G&%Q28Q28p-0f0Q6Rg01dhS77n0112<!#bQ&i2O1e!|r$Og01eEQ4}f0O6Q77Q75Q77f0O!#DA$MO!#F`$;!sf&1!#ou$f0O!#EW$;i2P2b!~v%POBQ!$FHlM!$FH6!zT+2S78!$FN&!$6t~!$6t~AQ4:!$F,778O3S79!xr$79!$F,0HQ!$6Fe4<Q!$5w%!$5l$!$5Z+!~z%!w''!$]N0!$5d;O7O3!yd%!#M3$!yI%3!s+$4!s+$5!s+$6!t'$!u[&!$DQ~!$DQQ!#611!vy,!#Aq+!x1,!$Xa,!$Bd/VQ1Bf1f0O3!$DU0!s`$J!$DU/!s_&f2f1!sT$!$DY8J!sL&3!$Qe$!$D]-!$Lp4!sR&4f!sP$O!$Da%SO!$Da6L!sS&5f4!sS%!$De4NO!$De,!#9%6!sg$6f5!t<'!$Di'1ea!uo&!{k$O!uo0!&b6&7f6O3S7:O3S7;O1S7<!#C^'1^Q1>f7O2S7=g01g:Q5`O1S7>f4Q4xQ1@g01hLQ1?Q7<g01hj!#6d'!$G$$6EQ6AQ!#^6+6GQ6IQ6K!#CQf!#C5BQ!#C0'!#Fo+7?!#C5'!#BN:!#E[$!sX'!#BC`!#q;%7>O2O;Q1MQ1!#3]$?O1S7@O1S7Ag01iJS7B!wm'Q7>!#I-'4Q4RQ7@!wm$?Q7=!~i$!sb$C!xV$3g01j!#\|$wf8f7g01jn!s5%!x\&!xN$8f7O3f4O5O5!sO$O1Q5h!sM$_!yb/f9f8O3S7DO2S7!$_g,!sG$MQ1Bf0!sX+f9O2S7F!#aF$7GO!#3d$L!s~2f8O2S7H!sq6Q1_!&bp%!w^&IQ!sl-!#L1'^!#L16^!#L1/7J!#L1;^!sW-!#L1-^!#L1<vO4Q7J!zo&_!#L11_!#L1,R!#L11R!#L14T!#L1[B!{a5`Q1Bf!uf$K!{fJk!s+-mQ7?O3S7L!s-$Q6p!s?,!|0&!x6$MO3S7N!|0B!#_W$!x8/Q7I!xQ/!xH$!sv$O!#_L&!#_F&fBO2!#@9%!|`[7Eg01kRS7P!zq+O6!#Ue47D!#Gg$QQ!sO$!s;-!#zB$BQ7Q!u1$H!#fn$3!z3,_!z37_!z31R!z3<_!sW-!z3/_!z3=wO4Q7R!z3&`!z32`!z3%Fg01m5S7SQ1Bf;O2S7T!sO-Q7T!zZ-T!zZ2T!zZ5V!zZn!zP,g01mUS7U!#ScVQ71Q6m!z:&S7VQ2OQ6hO1Q7VO8!zJFr!uV%!|2%W!#lT,Bf0!v@$!vX$DO2O1f8!#Gu%!zBNi2Q5cstr!#8]$Q!zQ0!vw%7FO2S7XeQ7X!z2%f;f:O3!|4'!#6f,!s>$!|8$!{|&:O2!#Kd,!$%i&!#SX~!#SX%f!#z6%!#SW+]!#I4~!#I4Ra!{g$!|L$p!#fC&!#_p7!#SW+T!~i3S!w;&<f;O3S7Y!~u%ZO!$hi%f;O2O2f;!$Y/,Q!#Q$5!&Yl+S7[!tK1!#Jc,!sP$!#SY+UO2S7\p!#a'9!%3[1F!#Qd/!&ZJ/S7]!s{,TO2S7!v$$!$|a&!#QZ$ZO2S7_!$YK2a!#4]$`!#Jo/7Y!s|%!v}$!#KZ6OOf|Q3vf{!#Jy%!&Zu'Q4F!$Hb$!#W&EaQ4Y!#S:$6z!$<L1YO2S7b!#Sy87^!#g/'PQ5W!#hB$b!#U<9j!#i]$7c!sc'\O2S7d!sz4a!#VZ+!$GN'6{Q5cQ5[O!$S\G]!t8&e!u<,!w8$f!t:4`O!$;k4XO2S7g!s{4!#mQ$S7hQ5TQ5!s1$!$Q|'Q7[!#X'@7]!vG'66Q68O4Q!$T_9Q7_!vq+!#nA&O4O4f|!$H>/7a!$Q}$7j!$:t77k!x}5O7Q4|Q51Q57Q5!sq$!$1/I5<Q5;!#YG%!$1/%!vh,!u3'7d!uU0!#[^$!sJ/!wS'!|',V!#[X-!#mG;f=f<O3S7l!{m%m!ww-bQ7i!x}G!{@%S7n!xR,[O2S7o!tK9!}C%bO!#]|/!{h+7c!{R/!#]P/!#40+[O!#^2TU!#^266zQ6{!{o/!vMCp+01TQ7l!#pi0!|J-O4f}f0f|!y5&]!$18-pB!$O?37aQ5>O3Q5AQ!$NV37kQ5DQ7j!$NQ55EQ!$N;%7jQ28Q!$N1+!s|%m!z}$f0O3!t<$!sA-!xo5?f>!#S/%!sZ+!#i<~!#i</f@!#3C$!#<b+a!#<b~!#<bRep+01dp+01c!zr$p!#<l/!#uh,!#<b+X!yD3W!w,&@f?O3S7!%b`$7!&L~'f?O2O2f?!#iCH5WQ5P!z2&=!#9?1]O2S7r!{->!tm$!zs,4VQ7cO!#z{/!sb25c!~8&s!sm3Y!#3bB7p!#3V$t!~A,!#il'7n!}-'!#3dE5!#8f&u!u`,^O2S7v!tM9!#3d$e!#3d0!s`+\O2S7w!t24!#6}$S7xQ4cQ7h!#4&?^!#4&UX!#k67bQ7e!#nLBQ7q!#4\,!#8K&O4O4p+01AQ5fp!%N/$Pp+01!&b0-3!$Mt2!~]:>f=!~]-S7yQ5gO3!$<q&!zf$!#I'$qQ5pO3S7zdS7{Q7z!#X-%5p!sD$!$4I%n9S7|!$M1%!t:5Af@!{e%}!y4%~f0O2S80!tA$!#X>$f1Q1qf0!#QP$28Q!st+!ya$1qO2S81!tq%!$1Z$7~!tN+Q7|!${k%S82!sz/0Q7}g01nVS83!s1$20<S84Q7}!#RH+f!#RH6f!#RH/85!#RH;f!sW-!#RH-f!#RH<~O4Q85!#RH%g!#RH1g!#Qy,Z!#Qy1Z!#Qy4\!#QyCL!'<`&:O1S86O2S87!$>[+8!#|>%1q!'=2%!sH%8!$>f'89!s/':!$>f/86!$>f38;!$>f/!sk,!$>f%8<!#SW889f7!$>V$8=!$>V,!yR$6^g021VS8>g022BS8?Q1Bg022kS8@!s1%3T!sR$b!ws+Ag0245S8!sj%K!s%-LO1O1S8CO1S8D!sS%EO3Q!s{$Q!sV%8DO2S8F!s4&1LO2S8GO3O3g024^S8HO2!tf%Q8>!s_'E!s/'@!s+$A!sq'CO2S8I!t/2!z'+S8JQ!t%%O3Q!s~%!#VR$!#jv$!#^2&_Q1B!s+'af3!#f~&O4f!sC+!s8%f3!#^_%3O2S8KO4S8LO4!#^f'!#W7Wm!#^d,!$A2$SO2S8MQ7?O3!#^a&!#WJ'!#XA[8M!srh!tp%!{#$N!u/,8MQ7M!t|i8NQ73g025JS8!zf$7MQ13Q1|!w{$!t/3!$0,87V!w:D73Q!t,,;O3S8P!$/I'O8!s$%!#[S@!s+$Ci2R4__x!#5c$RQ!|f,!#i>'f!#Yi0!#\'$!yV$Q!sL&3Q1_f4!#aU%S8RQ1sf4!%SK/qf4O2!s=%88!#4:2!s+2!$DZ'!s+$R!#d@'MO2S8S!#Ax2eQ1!&%6$8TQ1yfBfCfDfHO7!#]M$i2S!$Cp%3!s7$S!#]^L!sV%i2T!sg&4!s7$T!#]f-O2O2S8U!#:,-7}!#9Y%V!#9}$!vk&X!#9z+1!#:u$W!sF&!v_$2f1O3S8X!#6E&Y!s>&1f0O3S8Z!sd,2f!~t$[!sd$S8\!#7t%8\!wQ'f!wI$]!s>%g025m!t@%f1n20!#Ja&12!s-%0i2U1m!xi$Ui2V1n!s1$VS8^!u/&8Y!wK$U!s+$VS8_!$I60fCfB!wC%`!$K#%S8a!#>Q%!s9$O3S8bQ!$4i~!$4i2fD!#Bf$!#JS+e!#JS~!#JSRip+01hp+01gp+01fp!#J]/!#`U,!#JS+\!{Y3[!wC&DfCO3S8c!wH%!%jW'f!%T3$C!#JSH7cQ4V!#Dp%9!#JS1aO2S8e!#EW=!tm$!#EY+5MQ7s!#T`0!sb26z!#Gs$8f!sm3]!|[%g!#GP9!ux$8c!#GI,O4Q!#[o4!#Ln%S8hQ5=Q7n!#JdG4!#L8%8i!uq,bO2S8j!t[9!#Bc$i!#Jd9`O2S8k!uo46!t2&lQ5ZQ7xO4S8m!#Jg=b!#JgU\!#Jg65XQ7uO4Q!$KW+!sg78dO!#KA2!#Jg+EQ4rp!%h-$Pp+01d!$6}0!#GJ&i!#GJ6i!#GJ0n!#GJ;i!sW-!#GJ-i!#GJ;p+01BO4Q8n!#GM%j!#GM1j!#GM,]!#GM1]!#GM4_!#rHYp-0!#85&!#Cz1I!#Cz3JO3Q8GO3S8oO3S8p!#CZ1!#CX8!#CA%2Q7KO4f2!s=46!$P>$!#CK^8MQ6pQ6s!#A7gM!#D?3PO2S8q!#D?rq!sr&S8r!su'g026MS8s!sc7f4O6!#ANNW4__p!$8#$W!xR-!#=/$!%lC%!#=T$Q1_f1!#A[52O2S8tf5!#@uEWf0Q77Q1yQ8Sf:fBfCO6!#@Q$!#@@Q!#@%'!s-$;!s+$M!s2-!s8+!$K-,7yQ4}O3Q!#Th9Q80!sF$!#T288!$t?$!#Sw582!s]/0Q7}Q!#Ac,8V!s^%!#AX18W!$Lb%271S8uQ8XO1!#AM&vQ8uQ8ZO!#W\&8[!sR$S8w!#A=&w!sH$]!sY'g027J!#A6>!#eK$!s+$0S8!#<U$BQ8v!wZ$:!s+$0S8yQ8a!t#$b!$2/%<Q5iQ5>Q5jQ!%#K'1O!%?l3!s%%|!$xh/8zO1S8{O1S8|!%#|%8|!#G^$}O2S8~O!%#|5!#Qo+90!vo&<S91!%#|58~O2O2Q9!#6C$<Q90O!%#|,5p!sG'!%#l$!s3$6Q5rQ!%#b18}O3O3S92Q!%#]'!s9$!%#]&92Q90!%#]/!#Ca~!#Ca&Ep+01_!#Ca,f!#Ca~!#CaRjp!#Cf4!#gE1!#Cf$!#Ca+]!#Ca2\!#Ca%EfDO3S93O3O2S9!&qq'fDO2O2fDOMO6S95!#@c<!s+$7eQ4b!#Ca%|!#Ca$8!%Hx38g!#>f/!#sf4!#AL&!#C1+^O2O2S96!#?r9!uH$93!#C11bQ8mO4O4S97!#BmB!#Ee$S9!$}g,cO2S9!$}g?j!#Bm0!#F5'8f!#Em&S9:O4S9;!#BR;c!#BR,S9!tl;!#BU3]!$#h/9!%S8&S9>Q69Q8h!#F#7!sm/94!#C5,!#F4$S9?!#B^+FQ4vp+01E!#B^%e!%1Ep8{!#4M,9@O!%-J29A!s95B!%1E%9BO2O3S9CQ!%1@-!%10-!sd$!%108!t:$2O3Q8}O4S9D!$%d/!y=/9;Q!wU29>!v`&90O2S9E!w,+!vV'S9Fp!$+Z-!%P7,!%O#,9GO2S9H!v{8O7!%0u/9CO2S9IO!%0u1vO2Q9I!%0u29C!%0u@!ub$O4O2S9JO!%0u,!s^$9JO3dQ!%0pR7nQ5=!yZ%7g!~K%9!$p/39!#KL$!zV'O4Q!#|v+!vv%!$oz3_!#KH-!#{@;fFfEO3S9K!~T2fQ9:!wU%L!~TC!#4X$S9M!~T,dO2S9N!tK9!~T%k!~T2!#55&8i!#5#+S9O!~Q<d!~Q0!%Dl:!~Q4^!~Q1Q!~Q+RQ6;Q8l!#R`5!vY<!#3I$9K!#~s1!#P3%9S!~f,GQ!zi%F!zi&f!#~}3=!#=/$f0O5!#=,%95Q!{p'!{N:Q!%fLG!#3N7!sD8!s+$24!#34-T!s3/UO1!s$AS9V!#3d&V!#3d$WQ4GQ!%fQ/!t6%6O1S9X!sZ%Y!#3^,U!#3y/!#4</T!sA,!%fN/!u2'!u/%S9Z!t\,[!%fV%9[!t\%\O4S9]!#4[%!v{'!$'=-9=Q90O3S9^!#4+3!vD/!v}1!%]5&!v-7_O2S9`!ss94sO1S9a!sS,bO2S9c!$3Z19d!#5:GWO2S9e!#5:19HO2Q9e!#5:3W!#5:A]!#5:'f!#5:/WO1Q9fO3d!$4x8!#30-9OQ!}K29RQ9E!|p+!|+0f0!|'A!$0&&9^!%We%9HQ!%X%'9\O3O3!s?-BO3!$0@19dQ5DQ9^Q9GQ9_Q9b!$0@%9\!#WW%9_O2!s1'bO2O9O4Q9^Q!$0P49Q!y7$!$0P=_p+01!'BA0!sX+!#dy~!#dy0Ip+01c!#H>,j!#H>~!#H>Rnp+01mp+01lp+01kp!#e04!$0q$!#H>+a!#6w2`!#:]%IfHO3S9g!#H>$h!#H>'HO2O2fH!#dyIuQ5X!#<q%o!#dy1fO2S9i!#8a=!tm$!#8N+7bQ8!$;f$!$-J+!sb15Z!#9j%j!sm3b!#=IB9g!#==1!$27&9MQ6|!|l$O!$0KEM!tO&k!u],g!tG;!#=E$nO!#db8eO2S9l!t/4!#@^$S9mQ7gQ8fO!$0H>g!#d_Ua!#=]0n!wC'9EQ98O4Q!$2'4!sj/9h!wu,!#B/'!#4<&JQ!%W_&9`Q!#752p!&Jn$Pp!#c~$!#d{+i2X2K2pB112X!$0j8!u-$_!~w4S9o!$0h/!#W2:!s%~!s%N!#K8-!s$~!s$$S9pO!$3l&9p!$2M%!#JT$qO3S9rdS9sQ9r!#^5%9qQ!#]V'!$3r2!wB$b!wB,S9t!yO%uf!sv$v!$3p09p!$3p6!y|$9pO2S9w!$3p-9u!tG/f0!sJ&x!$3p09tQ83!s+$4Q9t!#kB+o!#kB6o!#kB/9y!#kB;o!sW-!#kB-oO!#kB>HO4Q9y!#kB$20!#kB020O!#kB+c!#kB1c!#kB4e!#kBB87Q8:Q8;Q!$2?<Q8=!#kT0B!$0SEFO3S9z!#kw,!$0;8!#k_18Lf1Q6a!#k;D!#hh+!$-+^E!x2+{!$-1,q!$-1-S9|!t8C!$,B9!#jK95O6S9}!$ipGmQ9{O3Q71!$,h,3!#Gp$3S9~!$,m'!#lbc3!$c>+!$/hB!#mVE7LO!%8_GLQ73Q!$0+Y!s+$R!#mZ3BQ8tQ!#mS,3!$j9&1Xf5!|#$_f2f3!$yU'!$<+$!s7$!%9\'!$0A$!~=+:0!sM%:0!$00S!#n?'!${M'oO2S:1Q2i!#Af2nQ2!'IR$:2!sN$fLfMfPfdO!%MM$!#nk$!$03S!s+$!$0$4:3!#6=-9t!#5i$:4!#65$8^Q!$,e$_p+01!'Uz,S:5Q9pf1O3S:!$nA&!s9$O3S:7!$,c~!$,c4Mp+01g!#Gh,n!#Gh~!#GhQ22p+021p+020!x<$p!#Gr/!#iF,!#Gh+e!y$3dQ1W!y$%8!#G\'LO2O2fL!#G\H8iQ7!#ht%!#D>'_O2S:!$,d2jO2S::!#Bp=p!#Dx%:;!#Gl'rQ9j!#[`0!se26|!#E:$:<!sp3fO2S:=O2S:>!#Dr9!v#%W!#Gr0!$/V4!#J2%S:?Q7oQ9M!#H'G7!#k]$S:@!uw,kO2S:A!t[9!#<d$2!#H-9i!#G:2QQ69!t/&BQ7wQ9mO4S:C!#H-=k!#H-Ue!#H-/:D!#H--kO4Q!$/M4!sj/:8!#H-+7fQ9!$QS/NQ9`p!%;4$Pp+01m!$,j722!#AN522!#AN/:E!#AN:22!sW-!#AN,!w,%!#AN;KO4Q:E!#AN%3!#AN13!#AN,f!#AN1f!#AN4h!$,j\!#A?>9zQ8p!#@sB!$,=01Q8KO4f3!#A,G!#>tFn!%%X+r!tb$pO2!$+KI!#B4D!#AD[!#A%In!#A%'!#@n6!#B196!$,V&!#>zTi2Y4__p!#]_$Y!xL4!%&E$IQ9!xC$QQ8RQ1Xf6!#?0%3f4!#?0'f8!#>VR!s+$Y!$,u$!#>R$!#>:&:!#><$O9!#>:,!$-#ZX!s+$M!s2-!s8+012!$+K&9o!$+b$!#Np:9v!$-#0!#NA/9w!$-#-!#N--9x!$-#09tQ!#?b,:4!s^%8xQ8yQ:6Q8uQ:7!$+8-:;!$+835O1!$'d%!#5Y+3S:FO2S:GO!$'i'=!&Na$:HQ1=Q7@Q:HQ!%9W'nf0!#4l'!#7>%g027kS:IQ1>Q1;g028VS:J!s1%9?S:KQ1>g029]S:Lf0O1O4O3S:MO2S:NQ2Pi2Z2bsn101!$/#$21112Z00!t'+:]S:OQ1^Q1>fNO2O1S:PO2S:Q!$,K':R!$,K1!#86$:!'Zd$!sD%7AQ!%;T-!su%!tS$SQ7CO3S:TO2Q7AQ1MQ!up-f0Q!tt$!tn6:QO3i2[1o!tT$[!tQ&:OQ:SO1S:U!vm&:HQ6;Q!t|,Q4xQ:H!#9K%:UO2S:VO2Q!v^'Q!vY$Q!vT$Q:LQ:T!vP%g02<0!t%$O6!wU,mQ:D!wV,fE!+F[3Q:;O2!v$'5q!v7-6!#g~%:;!$00+:FO3S:WO3S:Xg02=Q!sD$k!s>$!z9%:Hg02?2!tM,X!#9i'7@Q:!|$%ZS:YO5S:ZQ:VO3e!u|&!s5$Q:H!$0m~!$0m4!#:P$!#Fk,o!#Fk~!#FkR3!#Fp5!#gd1!#Fp$!#Fk+fQ8TO2Q8SO2fMOMO6S:[!#C;<!s+$98Q7f!#@B$8k!#F?$!#C9+!#@t&:>!#@d%vQ9kO4O4S:\!#}D2!#D#&!#Eg+g!#A|$]!#BP9y!#E\/jQ:C!t$%^!#E@B!#|g%:_!#D^+lO2S:`!t79!#@V,!t>,!#Hf':<!#HC&S:aO4S:b!#E$;l!#E$,S:c!tl9!#E'4f!#E'-!tP&S:dQ9EQ:?!#HO7!sj/8TO2S:e!#E-'!#H_$S:f!#E1+OQ9cp!%Vh$Pp!#Nq$!#{pB!#x'4!s8/EQ4IO1S:g!#bz3:h!s95i!#{C%:i!#9%$jg02@Sg02A?Q4}!#zr5!sk$!sQ$k!#{h,EQ!#{`%:l!sQ-g!sQ%Q:FO5S:m!$0@/!y@/:bQ!wX2:dQ:Q!w$+!vN'S:n!vQ%!wh&!#|>,!#z2+O2S:o!vp8O7S:p!#yy/:jO2S:!$rw%!#yy+cO2Q:q!#yy2:j!#yy@!uW$O4O2S:rO!#yy,!s^$:rO3dg02AkQ10!t_'!tl%!#7T%=Q:WO3!#6s':YQ:!v%$59Q1Zg02COS:sQ1AO2Q47Q!s1$g02D8g02Da!w8$<Q:kf0!}4=!s+$9MQ7o!#39%e!#39%`!{&3:!%5,$Q:9!wJ$O4S:tQ!$/B+!wi%_!#392hO2S:uO2S:!$zo32J!}t,99Q:a!s{%w!#34B!#53$S:x!#34+mO2S:y!t/3!#34-4!#341!#5h&:@!#5Z&S:zO4S:{!#34;m!#34/|!tl9!#344g!#345Q9EQ:B!$@\7!sg0!#X70fQ2!$c2$:}!sp,!#SA'~!#QS%5p+01P!$#-&cQ5BO3!|0%2P!sC%oO4!$#w%0!$%1%:pO2S;0f0g02EQQ;0O1O;!#=N%:[Q!|q'!|R:!$=[K!#4G614Q5!#qC%S;1!#4;3;2!s953!#4N%;3O2O3S;4!$=Q/!$0V-!sd$!$0V+!#47-!t:$!sA&5kQ1{!#GS&!$lq$;5O4S;6!#4MM!xq>f!&86%S;7!w}'!#4x3S;8O4S;9!#4{8!#866!'8d+!v5%:!s3+2S;;!#5D9!#5A/;4O2S;<!#5A1:oO2Q;<!#5A2;4!#5A@!vK$O!sx$=!#5A-!s^$;=!$>P>!~R/:{Q!|j;6!%-F%;!$Aq&!#JH'OO!xW$S;?!|e+!{v'!{t%!v-%O!v-&o!$9m5!$PP$:=!#GF+;5O3O3S;@Q;7g02FmS;AQ1<Q;@!#HE3!ug$!&=a$;7Q5u!sn$k!sh$!#HV%!xq&6!$:u':[Q!x['!ws:!|eCE!|V31!|h4!s+%8zO1S;!&zC-;!&zC3S;D!s95E!|w'E!{z%F!|w0!&z#-!sd$!$GJ,OQ3r!#Q6$!sF&C!||1OQ;BO1S;G!}+&;G!t0%HO4S;I!%JS5!#Eu7!#E`;_Q8TQ!,I]%5!uB%JO2S;KO2S;L!#E{5Q2PQ!}7%M!}79EQ!|n,S;NO2S;O!|qHFO2S;P!|q2;;O2Q;P!|q4F!|qBI!|q+Q!|q0FO1Q;Q!$HCD!#=H7:vQ;>!#<r-!}CH!#;/7{!#G8-;RQ!}F4S;S!}I+O!}IJe!}I-H!}I%TQ;LQ!}D&T!}D4eO2Q;J!}D%L!}D$e!yz$H!}D$Q8T!sD%!}B1!xf&!xD:!}B4!|p/!#HV7!s%:9ZO1S;!$Dp=S;V!s95W!}?'W!|5%Xg02GKQ!$QG4!sc$2!''|+E!#<K%S;Y!sE$UO1S;ZQ4EQ;YQ;Z!st%[O2S;\!}'&!v#'61!{E:S;]!{H1XO2S;^!{H3OO2Q;^!{H4X!{HB\!{H+_!{H0XO1Q;_!$BQ;!{EA!#3'::}!xx$S;`!#DJ-!#Eb+;a!~v$!zq'!$B}$!zp=:!#BS%;OQ5@Q;Y!s2$[O3O3Q61g02H7Q;NQ60!wB$[!#l>%60O2O5O4Q!&Vc$:[Q;]!#]w-fN!#`:$!#Y5~!#Y5&!{b$i!#Y5+20!#Y5~!#Y5R4!#Y:4!$Ax7j!#Y5+gQ:}O2Q2MO2S;bfN!&H6-!xK%!#5>:;RQ6;!#?39!|%%!xv77!#a+%!#r\'3!#r\63!#r\/;c!#r\;3!sW-!#r\-!#qy$!#r\:LO4S;dQ;c!#r_%4!#r_14!tE%e!#rb%g!&[&$;f!#re+g!#re4i!&[:6;g!%lvK!#r_-o!#rT;c!#r5`nQ6pQ!%tC+!#os&!%=SLn!#rh%;JO2!$4G'!#p:HQ1!$v[/7O!$v['1!%98$!sz%!#oP4!&Uf4o!$II%XfW!&'l&xQ1BfWO2fNO!%7m$!%uiZ!%4H%SQ;K!#nG'2!s:$!#3g~!#3g&!|?$j!#3g,1!#3g~!#3gR5!#3l4!$,h$!#3l2!#3g+h!x&3g!x&&PfO!x&%S;!$NJ+OO2S;iO2S;jfO!&UJF9mQ7w!#Z7%!'33%!#X5+!#:s&:v!sH&kQ:B!#:`$!$KO0!#Xx&!#Z4+i!#QD$k!#;`7f0!#;T/NQ:zO!$+]E!#\/$S;lQ!#Z5'nO2S;m!t38!#4:%5!#Z51!#\d&:_!#\V&S;n!$+B=!+YV+O!$+BKh!#E~0!sH&2IO2Q:<!$hC7!sj/;hO2S;o!#Yu'!$1V&!#8m&Q!#8m%P!#8m$20!#8m3!&-x,2M!tZ$!#3?'!yo-f0O2Q;iO2!z$D!&I<,3S;!%\G$;qO!&/G224!#:&64!#:&0r!#:&;4!sW-!#:&-4!#:&?MO4Q;r!#:#%5!#:#1!tB$!#9|%h!$,`1h!#9y4j!&#n^!&/M5c!&/CI!&hw$!&/&'!$+j'M!#C`$n!$+q$!&/2I!#8{4!xb%!%K-$1!zY&f1O2Q!&/9+!#8w0fXO!#A7$O2!#8Y_:}!#y9$!tS$;b!#O++!#bT2!y~%!&vf,!$lW%3!{/&;!v@$!#96~!#96&Qp+01k!#96,2!#96~!#96R6!#9;5!$?}+!#9;,f0fP!#8MGjQ7r!#gW%!$?2%!#6M+!#4K&;!'D|%8eQ:!&fq$!$`41!#78&!#8M+j!#6,-!#hA5fPO!$>P/9lQ;n!#8RFw!#6P,!uo$O!$_3>26!#8L1!#:y&:x!#:k,!#8I:o!#8IUi!#8I8HO2Q:@!#;3$!sj?!|#1hQ2T!$uI0!#|<'!#8[&R!#8[%Q!#8[%1!#8[56}p!#?b8!$FV2!#LZ7p!$F`+;pfO!#B@$!%qN6!&/A1!&h=2Q:up!&-%'Q;!t?$!&hCF!{^'1Of!+'E,fGO^Q;j!&`y$\3DP!#4X$\Q;`f0!%=m%MQ:Pg02ISfNQ!#Ku2;eQ;fQ!#J}M!&8u;!$<'Q!%\eH!&dz,S;s!#K-';s!&94GvQ1XQ7WQ1sf1!&e5%!#J4-f0fXfO!#8&`O2O6O4OB!s$%!s:$N!s+$!$:CA!&[19!sJ%P!sr2!%B8A!&[}:!sr'i2]3ZL!s;%]i2^3ZL!&;7$^i2_2ZL!s2$_i2`2ER!s2$`i2a3RD!sX%a!&\^mQ!&\^77:O2S;t!&\Y&!'LO~!'LO~!'LO27;O2S;uO!'{u8;tO3S;vO2O2Q;v!&\n0LQ5^!t,1!&9W1U!&sC%!&siAp!%w@$aQ5Np!&8T$!#H%&u!'{,$5Y!#6o/7:O2!+190OOfwQ3v!'Fy8!&\}Gi2b2d!sD%!'Ey$O!%GJ$i2c1l!$=U$c!zy%2112L12cfhfFfBf6f2f0O6Q5:!z9hH!+8D:DO2S;w!z;'O!z;~!z;T!+'&6!&?[7!z;,F!#<&2!y&%!%|G%!zG8wO3S;x!zG%xOMf0O7f0i2d2HP!ww$di2e3ms'!s3$eO:!~t$1i2f3_H!#<I$f!xq%!xG%n201100001012!s/$!%Li%!#4\$3!sLCi2g4DPOS!s4$g!sTEh3_H6!s3$h!sS'1!tO?4!tuH5!tGEi3_H!{K%i!sSEj3_H!{~%j!sSEk3_H!|Y%k!sSEl3_H!|n%l!sSEm3_H!}g%m!vKCi2n3_H!s3%n!t$Eo2_H!s2$o!sR?2!sR$p4ROO!w-%pi2q3FR!s3%q!s+$6i2r2H!#N~$ri2s2HK!s2$si2t4RDO!s4%ti2u2fc!s2$ui2v1F!s1$vi2w2t!x~%wi2x2t!wi%xi2y2t!wH%yi2z2t!w#%zi2{4s11v!s4${i2|4s10!s4%|i2}3s5!s3%}i2~3s4!s3%~i302a!{c$30i312a!t@$31i322a!t@$32i332a!t@$33i342a!t@$34i352a!wx$35i362a!wW$36i372a!vn$37i382t!sJ%8i392t!sJ%9i3:2t!sJ%:i3;2ra!s2$;i3<2d!}X$3<!tp$<i3=2dp!s8$=i3>4file!s4$>!sF$9i3?4rsa!uF$3?i3@2t!sT%@i3A2g!s2%Ai3B3sp!t?%Bi3C2lo!s2$!$Vo$Ui3D1s!s7$Di3E3m!x}%3Ei3F4s0st!s4$Fi3G1!wo$3Gi3H1k!s1$Hg02K2Q1TO1ei3I5GZUNG!s@$Io").
Qed.

End CaseR.
