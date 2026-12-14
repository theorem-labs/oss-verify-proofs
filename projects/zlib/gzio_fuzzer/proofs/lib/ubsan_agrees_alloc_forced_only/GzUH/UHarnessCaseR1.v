(* SPDX-License-Identifier: MIT *)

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
Ltac2 kr_t_UHarnessCaseR1 () := KReplay.lz_vm "#$BCC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only2Gz;GzContracts=gzbuffer_stmt!t2j3GzU6UImage5usegs!s~n5GzPcU9!s_$pc_uI47Corelib4Init9Datatypes3nat00I45stdpp9bitvector;definitions2bv00K!sh+7Numbers7BinNums1N02!sD=8positive!sKI3!tx<6option00I!tX=Z!sD/!sf24list00I!y7l6GzDefs4gzst00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!v#G1!u?25Peano2le!wQ/!x;72!sEA!s~4Logic2eq00C56Stdlib6ZArith6BinInt1Z6modulo!xq>Z02!z|j4GzUH<UHarnessDefs6hworldK!xGA!tNk3Lib2FP4frm0!uI|5croom!wP83and!xQ>!uc%1!{L=prod00!#5]x5ownedC!#33?7Z_to_bv!yc<3ad!siB;bv_unsigned!z2@3!u]y3gzf!t$y7mode_ok!t+y6api!t'm!}?7cells!|wn3Mem8bytes_at!v3m5GzRel8gz_!t&$!|;,5Lists7ListDef6Forall!#5O=2le!z?@1!s`>!uFn!#9`&zlen!|f=pow!xikSpec5Monad5implM!#3u<bool!#3uk3GzM9M!z0&P8run_op_p!uLu1MC!#;k;fstI!uElH:GzioDecode3gop!vIo!t&/;dec_op_body!~^|7at_joi!zA>sub!vw=snd!#3Am6MState2MS!s{n5Frame3mkR!#>9|TABLE!#BI<of_n!#5bk!tM52jt!#?B;!#H0&!#B%j6Common8PropExec7seg_romC:!uSm>!uS'CaseR15!s,$;hw_dp_bou!z1l!#3C,9implM_evt!z8n4Exec3!szq8StepFast;sf_evt_step!#<ToOps5gbi!w+l!s|%Lib8!#Sw&!t}s4gre!{h=!#Gd$!#=l<3ltbK!#S2C1!#F]@D!#GH%_obligation_1K!#PM?5Instr5instr05!sRG;branch_cond0!t+B!#QS&4tree02!sSO1!#3SC1!#RwH6bv_eqbK!#QS:!sm<?!s<2>!s}$!sE+:fetch_wor!#PO=bool02!t0Z8is_ecallI!x1M!#V+B!#=k$C:d!s-$_any!~uw8sf_cong!y5<!upB>machine_result01I!snY=!sn'state!v;C3Sem2w0!|rA6bv_add!z:I4sex!#6vw<sf_!}>&pc!z=B1C!{a78eq_ind_r!#=%y6!vE$i!vkA9bv_!#T<$!#;7nStepD!#U=&_!#5j&!w{D3Sem5alu64!#61Galuop01!v]z8alu!v_$!#7eM8!~%~gT!#?yr8evt_doneC4!#;Z%9micromega;ZifyClasses7rew_iff!sMB5mkrel!#<N24Znat5Nat2Z6inj_le!sH>9is_nonneg!t:69SatDivModCZ_mod!sP&!sW'!#=n:>pow_po!t#'!#`#74True!#V&=:pow!sf9!~I,:comparison!sp>7!sL%eI!uV5:ZM!vu,!s\$!xR$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula04!sh6=Ring!uA+7!sQ'0C!su;5eKind!#W-<uni!t\?4ki!#A>$!tXK!sQ77EnvRing5PExpr!vt8!sI22!t?D3Op2!t;G4!sIE!#Bj<!v<%1!v{<8B!um&C!z0@CZ!sT$Checker_sound!sXA=!sX0C!y`<4find!#;G76!#;G$!#PA~!s,$8c16_tail!{7F5!xDI3!sMI5!un89False_!{Z5!sE%5!sE$!#m>3!#4X-1!#VBn!vR26rd_op!#HbZ=ov_read!#et$!y++!#es$4List:!#ep$_inv!sE7?!sE,!wz$!u`o;!u`'Kit:zlen_cons1!#]m;6length!yMF8!#Pe=or!sC=eqb!#=lm7ZBridgeBinr64!#pv'_lit!t4v6zr_litK!#3+?!#:h/!#61D5Psatz06!sOK!#69>3Pol!#8eE!sp&2!u>N!#7zE7!#a<<eqb_eq!ykF3!#3D73not!#?E<eqb_neq!#M3Izext!#J>@:bv_extract!#p<=N!#TrL6BvBase@le!#3%$_to_wor!#KEn3Mem3zxb!syrAzext!v''!u3$!#K@y9b_add!#Qo~load_goal!#LJM6!sRHmsiz!#:>l!u/0?sf_install!u7$I!#PZC4core00K!sOJ!#]eI9bvmap_se!wex7sf_refl!#V1;trans!z8z5v_ori!#T'M9!tWz7alu!tYL!z^%3!wT{btgt!#BN}9lor1!#3Un!#@y38zxb!t/t!#t$/9case_stmt".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** A load inside the image's segments succeeds whatever the memory holds there (GzH/HarnessCaseR's text). *)
Fixpoint rom_all (segs : list Segment) (a : word) (n : nat) : bool :=
  match n with
  | O => true
  | S n' => match seg_rom segs a with Some _ => rom_all segs (a + 1)%bv n' | None => false end
  end.

Lemma rom_all_read : forall segs m n a, rom_all segs a n = true -> exists bs, ov_read_bytes segs m a n = Some bs.
Proof.
  intros segs m n. induction n as [|n IH]; intros a H.
  - exists []. rewrite ov_rdn. reflexivity.
  - cbn [rom_all] in H. destruct (seg_rom segs a) as [b0|] eqn:E; [|discriminate].
    destruct (IH (a + 1)%bv H) as [bs Hb]. rewrite ov_rdn in Hb |- *. cbn [rdn]. rewrite Hb.
    destruct (m a) as [b|]; [exists (b :: bs); reflexivity|]. rewrite E. exists (b0 :: bs). reflexivity.
Qed.

(** Step (refuting branches on literals) until the pc is the literal [pc]. *)
Ltac run_until pc :=
  repeat lazymatch goal with
  | |- evt _ _ (MS _ _ (Z_to_bv 64 pc) _ _ _ _) => fail
  | |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => br_lit
  | _ => step
  end.

(** gzbuffer's operand: a byte with its low bit set. *)
Lemma lor1_byte : forall e, 0 <= e < 256 -> 0 <= Z.lor e 1 < 256.
Proof.
  intros e He.
  assert (Hall : forallb (fun k => (0 <=? Z.lor k 1) && (Z.lor k 1 <? 256)) (map Z.of_nat (seq 0 256)) = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in Hall.
  assert (Hk : In e (map Z.of_nat (seq 0 256))).
  { apply in_map_iff. exists (Z.to_nat e). split; [lia|]. apply in_seq. lia. }
  specialize (Hall e Hk). apply andb_prop in Hall as [H1 H2]. rewrite Z.leb_le in H1. rewrite Z.ltb_lt in H2. lia.
Qed.

(** The operand byte after the operation's, for the cases with one. *)
Lemma rd_op1 : forall m dp b e d2,
  bytes_at usegs m dp (gz_bytes (b :: e :: d2)) ->
  ov_read_bytes usegs m (wz (dp + 1)) 1 = Some [Z_to_bv 8 e].
Proof.
  intros m dp b e d2 DATA.
  exact (u8ro_read usegs _ dp (gz_bytes (b :: e :: d2)) 1 (Z_to_bv 8 e) _ DATA eq_refl ltac:(lia) eq_refl).
Qed.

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

(** The kit, at this section's variables. *)
Let igb := @UHarnessKit.igb St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let room_k := @UHarnessKit.room_k St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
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

(** The join with the world unchanged (a case with no call, or a leaf call that touches no memory), after the
    bytes [pre] of the input were decoded. *)
Lemma r_join_same : forall (k : nat) c s0st m00 lo sp0 gp tp rsav s m (r : option G) file dp pre rest
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v s4v s5v s6v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) -> frm0 fc ->
  croom k r ->
  at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest (r, false) s
    (MS (mkR ra (wz (bv_unsigned sp0 + -192)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (dp + zlen pre)) s3v s4v s5v s6v (wz TABLE) (wz (Z.of_nat k)) (wz (zlen rest)) s10v s11v
             t3 t4 t5 t6)
        F (wz loop_join) fc None m (seg_rom usegs)).
Proof.
  intros until fc. intros HW FC ROOM.
  pose proof HW as (_ & _ & ENV & GZF & MOK & API & _).
  pose proof LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & L_frefl & _).
  exact (join_gen k c s0st m00 lo sp0 gp tp rsav s m r file dp pre rest s m r file ra t0 t1 t2 a0 a1 a2 a3 a4 a5
           a6 a7 s3v s4v s5v s6v s10v s11v t3 t4 t5 t6 F fc HW (L_frefl _ _ _ _ _) ENV GZF MOK API FC
           (room_k _ _ ROOM)).
Qed.

(** Case 25, zError(err): a leaf call reading [z_errmsg] (index [2 - err], or 9 out of range); no model effect. *)
Lemma case25 :
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 25.
Proof.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v s5v s10v s11v
    t3 t4 t5 t6 F fc HK HB HW FRM ROOM.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & DATA & DRNG & _ & DPOS & DLO & DLEN & _).
  pose proof (hw_dp_bound _ _ _ _ _ _ _ _ _ _ _ _ _ HW) as DB.
  change (wz (jt 25)) with (wz 93808).
  destruct d' as [|e d2].
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op].
    rewrite GRET. apply implM_ret.
    change (zlen (@nil Z)) with 0.
    destruct (rom_all_read usegs m 8 (wz 199712) ltac:(vm_compute; reflexivity)) as [bs HR].
    run_until 95336. apply evt_done.
    replace (dp + zlen [b] - 0) with (dp + zlen [b]) by lia.
    eapply (r_join_same k c s0st m00 lo sp0 gp tp rsav s m r file dp [b] []); [exact HW | exact FRM | exact ROOM].
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op].
    rewrite GRET. apply implM_ret.
    pose proof (rd_op1 _ _ _ _ _ DATA) as RD1.
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as ER. cbv beta in ER.
    assert (ZL : zlen (b :: e :: d2) = zlen d2 + 2) by (rewrite !zlen_cons1; lia).
    assert (ZL0 : 0 <= zlen d2) by (unfold zlen; lia).
    assert (ZL1 : zlen (e :: d2) = zlen d2 + 1) by apply zlen_cons1.
    step. if_cases K; zify_cond K; try (exfalso; rewrite ?unsigned_lit in K by lia; lia).
    step. step. if_cases K2; zify_cond K2.
    { exfalso. rewrite ?Z.mod_small in K2 by lia. lia. }
    assert (DP2 : dp + zlen (b :: e :: d2) - zlen d2 = dp + zlen [b; e])
      by (rewrite ZL; change (zlen [b; e]) with 2; lia).
    rewrite DP2.
    assert (EC : e = 0 \/ e = 1 \/ e = 2 \/ 3 <= e) by lia.
    (* z_errmsg[2 - err] for err in 0..2, z_errmsg[9] otherwise *)
    destruct EC as [->|[->|[->|E3]]].
    + destruct (rom_all_read usegs m 8 (wz 199712) ltac:(vm_compute; reflexivity)) as [bs HR].
      run_until 95336. apply evt_done.
      replace (zlen (b :: 0 :: d2) + -2) with (zlen d2) by lia.
      eapply (r_join_same k c s0st m00 lo sp0 gp tp rsav s m r file dp [b; 0] d2); [exact HW | exact FRM | exact ROOM].
    + destruct (rom_all_read usegs m 8 (wz 199704) ltac:(vm_compute; reflexivity)) as [bs HR].
      run_until 95336. apply evt_done.
      replace (zlen (b :: 1 :: d2) + -2) with (zlen d2) by lia.
      eapply (r_join_same k c s0st m00 lo sp0 gp tp rsav s m r file dp [b; 1] d2); [exact HW | exact FRM | exact ROOM].
    + destruct (rom_all_read usegs m 8 (wz 199696) ltac:(vm_compute; reflexivity)) as [bs HR].
      run_until 95336. apply evt_done.
      replace (zlen (b :: 2 :: d2) + -2) with (zlen d2) by lia.
      eapply (r_join_same k c s0st m00 lo sp0 gp tp rsav s m r file dp [b; 2] d2); [exact HW | exact FRM | exact ROOM].
    + destruct (rom_all_read usegs m 8 (wz 199768) ltac:(vm_compute; reflexivity)) as [bs HR].
      do 8 step.
      rewrite (zxb_byte e) by lia. rewrite (swrap32_small (e + -3)) by lia.
      if_cases K3; zify_cond K3; [exfalso; lia|].
      run_until 95336. apply evt_done.
      replace (zlen (b :: e :: d2) + -2) with (zlen d2) by lia.
      eapply (r_join_same k c s0st m00 lo sp0 gp tp rsav s m r file dp [b; e] d2); [exact HW | exact FRM | exact ROOM].
Qed.

(** Case 16 from 0x16f00: gzbuffer(file, size); a negative result ends the call. *)
Lemma c16_tail : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre rest : list Z) sz
    (ra t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s3v s4v s5v s6v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  gzbuffer_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) -> frm0 fc ->
  croom k r -> 0 <= sz < 256 ->
  implM usegs (gbind gops (gzbuffer gops r sz) (fun x => match x with (f, rr) => gret gops (f, rr <? 0) end))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest)
    (MS (mkR ra (wz (bv_unsigned sp0 + -192)) gp tp t0 t1 t2 sp0 (wz file) a0 (wz sz) a2 a3 a4 a5 a6 a7
             (wz (dp + zlen pre)) s3v s4v s5v s6v (wz TABLE) (wz (Z.of_nat k)) (wz (zlen rest)) s10v s11v
             t3 t4 t5 t6)
        F (wz 0x17010) fc None m (seg_rom usegs)).
Proof.
  intros until fc. intros GZBUF HW FRM ROOM HSZ.
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzbuffer HW) as (ENV & GZF & STKB & AL).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply igb; [eapply (GZBUF r file sz ltac:(lia) (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW));
               [ exact ENV | split; [split; [exact GZF | reflexivity] | reflexivity]
               | exact STKB | exact AL | exact FRM ] |].
  intros [r' rr] s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & (RES' & RNG' & STEP' & API')).
  subst ms'. cbn [fst snd] in ENV', RES', RNG', STEP', API'.
  pose proof (gzf_after _ _ _ _ _ _ (r', rr) _ _ GZF RES' STEP') as GZF'. cbn [fst] in GZF'.
  pose proof (mode_after _ _ _ _ _ _ _ _ GZF GZF' STEP' (hw_mode _ _ _ _ _ _ _ _ _ _ _ _ _ HW)) as MOK'.
  pose proof (hroom_after _ _ _ _ _ _ _ _ _ GZF GZF' STEP' ltac:(split; [lia | apply Z.pow_nonneg; lia]) ROOM)
    as ROOM'.
  destruct RES' as [A0 _]. cbn [snd] in A0. subst a0'.
  replace (ret_pc (wz 94232)) with (wz 94232) by (apply bv_eq; vm_compute; reflexivity).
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

(** Case 16, gzbuffer(file, size): [size] the operand byte with its low bit set, or 128. *)
Lemma case16 :
  gzbuffer_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 16.
Proof.
  ltac2:(KReplay.run1z (kr_t_UHarnessCaseR1 ()) [] "#-i1p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000g001TS10p,2Stp,3ptrp,2DSp,2ISp,2Clp,4gopsg002lp,8stack_ofp,4addrp,3zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&7dblocksp,7i!s0'3envp,5frameODg004GS11!tK&2Stg004fS12g005IS13g005gS14Q!s%1g006LS15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g0071S1=Q12Q13Q!sP%>O1S1?O1pB1000S1@!tM$Q1@g007SS1AQ1<!s%%g0081S1BQ1<O1Q1=g008Q!v]3O3O1S1CQ1A!s%'BQ1AO1!sl+!s%Vg009iQ!uz$:US1D!uq$!ui&EO1S1FQ1<O2!uM'!um$GO1S1Hg00;:S1IfUg00;TS1Jg00<3S1KO1O2g00<RS1LQ1Ag00<lS1MfHg00=LS1N!t3$D!s+'!t<&OO1S1P!s2%QO2Q1NQ!w1%RO3g00=jS1S!yl@!yU%8GZ_STACK!y`sp,6clientfVfUfTfQfPfNfMfSfRfLfKfJg00?JS1TQ1AfIfHO3S1UOOg00?jf3O1g00A=!u23fYfNO5f2Q!uR~!uRPYfXfWfTfS!uV$VfUfOfNfMQ!uM%LfKO3!uJ$B\S1V!sk%fZfYfXg00C7S1Wg00CWS1X!u@%Q1AO2O1S1YfTfRfUO7Q1V!tD'!s_$WfXfVfTQ1WQ1X!{>%!sX%Z!sR&!t1&WfVg00D7S1[!vC5!uV5fPO6g00ESS1\Q1;g00F9S1]g00FVS1^Q1;fTO2S1_g00G@S1`!~[2Q!zN%aO1S1bO1!zU%cO1S1dO2O2S1e!uE+g00G^S1fQ!#5L;!#50ifWfVfOfPOB!tD%I8S1g!yh4PO4!sE%JVS1h!sE=L3S1ifVfTfQO3!s9%MSS1jQ10fVfNg00NkS1k!xh&MfLO3S1lO1!sf'PDS1m!#47&!s7$eS1ng00QAS1of0O2S1pg00Q_S1qf0Q!~U&4Q!#65$rO1S1sO1S1t!vo%ui201xpB0120S1vQ1l!te$!zY,ZfWQ1e!th$R;S1w!tG$lO2S1xO5Q1VQ1qQ1ofNO2!s3$nQ1]fNQ1xO2fU!s:&qQ1xg00SQS1y!t_'!#4,%z!s6$D!s%-!s?&{!s,%|O1S1}O2S1~!t/-Q1]fU!}O-!#4f%4!s%=s!yc%O1S20!s1,!s,&2O2Q1_!t-&L!uW$MQ1_Q1RO2Q1oO3!tD$_Q1yQ!u#3EO1S23O1S24O1S25O1S26O2S27O2!s$?g00SnS28!#:9%0!}<$Cg00UFS29O2S2:g00UfS2;g00WDS2<!sQ$O1!{N6gopsp,4h!s,$5gfuelfQg00XXS2=g00Y5S2>!#:U&g00ZQS2?Q1RfMO2S2@O3O9fXg00\3S2A!#5g~!#5gL\f[fZfY!#8C%SfRg00]TS2BQ1]fOQ!zE&!|2$NfMO3S2CO2S2DO2!sB%g00^1S2EQ!uo,Q2@O3S2FO2O2Q2FOMg00^NS2Gg00_cS2HfLQ1\Q1;!yw$^Q1;!{#%dO2O2!tS$KfJfIfU!sL%fPO2fHfGfFfEfDfCfBfA!sf+fO!y=$5O1!t<$!sW%OO2f@f?!sK&2DO2S2IQ!#6#&a8O2S2J!s6+bWS2Kf\O1!sf'!uO%!wz%LO2f>f=f<f;f:f9OOf8!s_+c7Q1RO1O2S2Mf7g00dSS2NQ1<O1S2OfWg00e5S2PQ10O1O7O7f0!#8=%!w;$Q1YfVfTfW!#9'0]f\fZf[fYfWQ!#8s0]fZfYQ!#8nISO6!w'3WO2S2Q!w-&S2RfUfX!t-$Q!#8'~!#8'&ZfYfRfSOB!t?$!#7~4SO4!s@$h!s@<ifYfWfTO3!s4$jQ10fYfQQ!#7j'PfOO3S2S!#7j%Q!#7e%vQ2S!#6i1]fZQ2RfQ!{E&2SO2S2T!#6d-Q!#6d-QQ2TO2fX!#6d'2TQ!#5}3X!#5}02!{c$Q!#5B12Q!#5B02QQ!#4oB!y2/^f]f[!y6$X!y22^!yh%!y2IT!y25XO2S2U!y2+VfVfY!y2~!y22[fZfSfT!y2<T!y2<!s@'ifZfXfU!y2/ZfR!y2,QfPO3S2W!y25W!y22^f[Q2VfR!y2'!|D$X!y2/R!y2/RQ2XO2fY!y2,X!y25Y!y27U!y23U!y22U!y2BQ!#:t,2:Q2;Q!#:ZRUQ2=!#7_/?Q1RfQO2S2YO3O9f\Q!#:F~!#:FN`f_!{e$Z!#I9%VQ!#:A$S!#:A/RfQO3S2ZO2S2[!#:A&Q!#:<1YO3S2\!v`%\OMQ2GQ2HfP!{y3Y!#:2+XfW!#JF$fY!#9Y%TO2!#M+$fI!#::&!#:2+S!#:25SO2fDfC!#:2&[O2Q!#9z&Q2Kf`!#9u3QO!}@$]fBfAf@f?f>f=OOf<Q2Mf;Q2Of[Q!#9Q1!#3'%`f_f]f^f\fZ!#3'1af^f]!#3'JW!#3'4[O2S2^!#3''_fYf\!#3'~!#3'0^f]fVfW!#3';W!#3';!s@'if]f[fX!#3'-]fU!#3'+TfSO3S2`!#3'4`!#3'1af^Q2_fU!yw'`O2S2a!#3'-U!#3'-UQ2aO2f\!#3'+a!#3'4\!#3'6^!#3'2^!#3'1^!#3'B!xl+bf_f^!xlKX!xl5\O2S2b!xl+cfZf]!xl~!xl2_f^fWfX!xl<X!xl<!s@'i!{z$Y!xl/^fV!xl,UfTO3S2d!xl5d!xl2bf_Q2cfV!xl'dO2S2e!xl/V!xl/VQ2eO2f]!xl,e!xl5]!xl7b!xl3b!xl2b!xl@!#8odY!#8o7UO2S2fO3O9f`!#8o~!#8oOdfcfb!#59$!#H-%!#8o$W!#8o/VfUO3O2S2g!#8l:fO3S2h!v]%h!#8l'T!{t3]!#8l+\f[fSfRfQf]!#8;%XO2fP!#9$%!#8t%!#8l+W!#8l5W!#LQ$!#8^&g!#8l1d!#8l3U!tH$!#M$,OOf@Q2Mf?Q2Of_Q!#K<6dfaf`!~_KZ!~_5^!ui/_!~Y~!~Y2bfafZf[!~Y<[!~Y<!s@'ifaf_f\!~Y/afY!~Y,XfWO3S2i!~Y5i!~Y2efb!v53_O2S2j!v8'Y!yl'iO2S2k!~s/Y!~s/YQ2kO2f`!~s,k!~s5`!~s7j!~s3j!~s2j!~sA!w|~!w|/cfbf[f\!w|<\!w|<!s@'ifbf`f]!w|/bfZ!w|,YfXO3S2l!w|5!#_A2ffc!w|3`O2S2m!w|'Z!w|'lO2S2n!w|/Z!w|/ZQ2nO2fa!w|,n!w|5a!w|7m!w|3m!w|2m!w|>!#7od]!#7o7YO2S2oO3O9fd!#7o~!#7oOhfgfffe!~U$`f_f^!#7o%[!#7o/ZfY!#7o$p!#7o:oO3S2q!v]%q!#7o'X!xw3a!#5++`f_fWfVfUfa!#7>%\!#]#%RfQ!#7w&!#7o+[!#7o5[!#J6$!#7a&p!#7o1h!#7o3!wI$rO2!#Jh-OOfDQ2MfCQ2Ofc!#7r0!}r~!}r,efdf]f^!}r<_!}r<!s@'ifefcf`!}r/ef]!}r,\f[O3S2s!}r5s!}r2iff!wy3cO2S2t!w|']!xm'sO2S2u!}r/]!}r/]Q2uO2fd!}r,u!}r5d!}r7t!}r3t!}r2t!}r?!va9`!va<!s@'ifffdfa!va/ff^!va,]f\O3S2v!va5v!va2jfg!va3dO2S2w!va'^!va'vO2S2!#n,/^!va/^Q2xO2fe!va,x!va5e!va7w!va3w!va2w!va<!#5Sda!#5S7]O2S2yO3O9fh!#5S~!#5SOlfkfjfiff!}:$cfb!#5S%_!#5S/^f]!#5S$z!#5S:yO3S2{!v]%{!#5S'\!xu3e!#5S+dfc!#ly%e!#4z%`!#XH%!#m1'fQ!#5S+_!#5S5_!#Fu$!#5E&z!#5S1l!#5S3]!tH$!#GL,OOfHQ2MfGQ2Ofg!#5P2!|T5b!|T<c!|T+ifgfd!|T/ifa!|T,`f_O3S2|!|T5|!|T2mfj!v]3gO2S2}!v`'a!wQ'|O2S2~!|T/a!|T/aQ2~O2fh!|T,~!|T5h!|T7}!|T3}!|T2}!|T=!vE9d!vE+jfhfe!vE/jfb!vE,af`O3S30!vE430!vE2nfk!vE3hO2S31!vE'b!vE&30O2S32!vE/b!vE/bQ32O2fi!vE+32!vE5i!vE631!vE231!vE131!vE:!#3qde!#3q7aO2S33O3O9fl!#3q~!#3qOpfofnfmfjfi!#BR$!#3q%c!#3q/bfaO3O2S34!#3q933O3S35!v]$35!#3q'`!xs3i!#3q+hfg!#fL%i!#3@%d!#SM%!#f\'!#xK&!t_&!#3q3c!#Bw$!sK&!tk$!#3q-p!#3q3a!tH$!#CN,OOfLQ2MfKQ2Ofk!#3q2!|85f!|8+mfkfh!|8/mfe!|8,dfcO3S36!|856!|82qfn!vC3kO2S37!vF'e!|8'6O2S38!|8/e!|8/eQ38O2fl!|8,8!|85l!|877!|837!|827!|8;!v%%nflfi!v%/nff!v%,efdO3S39!v%59!v%2rfo!v%3lO2S3:!v%'f!v%'9O2S3;!v%/f!v%/fQ3;O2fm!v%,;!v%5m!v%7:!v%3:!v%2:!v%8!#39di!#397eO2S3<O3O9fp!#39~!#39Otfsfrfqfnfm!#@8$!#39%g!#39/ffe!#39$=!#39:<O3S3>!v]$3>!#39'd!xq3m!#39+lfk!#`n%m!~`&h!#No%!#`~'!#qR&!t_&!#393g!#@]$!#39&=!#391t!#393e!tH$!#A4,OOfPQ2MfOQ2Ofo!#392ifpfnfk!{t/qfi!{t,hfgO3S3?!{t5?!{t2ufr!v%3oO2S3@!v+'i!{t'?O2S3A!{t/i!{t/iQ3AO2fp!{t,A!{t5p!{t7@!{t3@!{t2@!{t9!uq+rfj!uq,ifhO3S3B!uq5B!uq2vfs!uq3pO2S3C!uq'j!uq'BO2S3D!uq/j!uq/jQ3DO2fq!uq,D!uq5q!uq7C!uq3C!uq2C!uq6!~eem!~e8iO2S3E!~e$t!~e~!~eQxfwfvfu!~i$pfofn!~e&k!~e0jfi!~e%F!~e;EO3S3G!v]$3G!~e+h!xo3q!~e,pfo!#[d%q!~4&l!#L%%!#[t'!#kK&!t_&!~e4k!#?Q$!~e'F!~e2x!~e4i!tH$!#@$,OOfTQ2MfSQ2Ofs!~e3!{d$tfl!{d,kfjO3!{a4!sB%lfkO3S3H!{m2yfv!u|3sO2S3I!v#'m!{m'HO2S3J!{m/m!{m/mQ3JO2ft!{m,J!{m5t!{m7I!{m3I!{m2I!{m7!uX5mflO3S3K!uX2zfw!uX3tO2S3L!uX'n!uX'KO2S3M!uX/n!uX/nQ3MO2fu!uX,M!uX5u!uX7L!uX3L!uX2L!uX4!~Eeq!~E8mO2S3N!~E$x!~E~!~EQ|f{fzfy!~I$tfsfr!~E&o!~E0nfm!~E%O!~E;NO3S3P!v]$3P!~E+l!xm3u!~E,tfs!#XV%u!}l&p!#JU%!#Xf'!#ey&!t_&!~E4o!#>]$!~E'O!~E2|!~E4m!tH$!#?4,OOfXQ2MfWQ2Ofw!~E3!{K1ofnO3!{H2}fz!uY3wO2S3!$Ax&fq!vf0pfo!vf%R!{Q/q!{Q/qQ3RO2fx!{Q,R!{Q5x!{Q7!$?-23!$?-13!$?-4!uB0~f{!uB3xO2S3S!uB'r!uB0qfp!uB%!$AJ/r!uB/rQ3TO2fy!uB,!$AJ5y!uB7S!uB3S!uB2S!uB2!}keu!}k8qO2S3U!}k$|!}k~!}kPp+01Ap+01@f~f}!}u$xfwfv!}q&s!wm0rfq!wm%V!}q;UO3S3W!vc$3W!}q+p!xz3y!}q,xfw!#VV%y!}@&t!#I5%!#Vf'!#b?&!t_&!}q4s!#=i$!}q'V!}q1!uX$!}t4q!tK$!#>C,OOf\Q2Mf[Q2Of{!$%F2!vL/f}!uE3z!uE,t!vO0sfrO3O!#]I/u!{;/u!sT0tfs!v}%XO2f|!{O,!$Cg5|!{O6!tZ%{O2S3Y!{Y3Y!{Y2Y!{Y3!tn+v!tn/v!tn0uft!tn%ZO2f}!tn,Z!tn5}!tn<|O2S3[!tn3[!tn2[!tn0!}Gey!}G8uO2S3\O3O9!xG$!}J~!}JTEp+01Dp+01Cp+01B!}T$|f{fz!}P&w!wa0vfu!wa%]O!}P:\O3S3^!}P%^!}P+t!{13}!{1,|f{!#Tm%!{W&fx!#Gx%!#T}'!#_v&!t_&!}P4w!#<t$!}P']!}P5E!}P4u!tK$!#=N,OOf`Q2Mf_Q2Op+01@!#<I2!zv$x!zv/y!v;0xfw!v;%_O2!~l%!zy+_!zy4!#5g$!z|:!tM$O2S3`!{#3`!{#2`!{#1!th+z!th0yfx!th%a!th%B!th,a!th8B!th?AO2S3!$=Y23!$=Y13!$=Y-!|ge}!|g8yO2S3c!|g'E!|g~!|gTIp+01Hp+01Gp+01F!|q,p!#;Q,!|s&{!wt0zfy!wt%d!|s;cO3S3e!|s%e!|s+x!|s2!xX+!|v$!tE-wfvfu!sD$!|N&|!#FZ%!#S?'!#]d&!tk&!}#4{!#<&$!}#'d!}#5I!}#4y!}#$!#<\,OOfdQ2Mfc!}#&D!}#3!{0$|!v:0{fzO3!uE'D!{,+!sI/|f{O3O2!{>8E!{>?DO2S3f!{>3f!{>2f!{>/!tL5}f|!tL<F!tL?EO2S3g!tL3g!tL2g!tL+!|bd!xo%!|e7}O2S3h!|e'I!|e~!|eTMp+01Lp+01!y|$Jp!|o0!#:l,!|h%p+01@!wf0~f}!|k%i!|k;hO3S3j!|k%j!|k+|!|k6F!|k0!tK%!#QR$!sD$!sX%p!#60$!#]3'!|v&!su+!tq&!|q3!s=$!#;N$!|t'i!|t5M!|t4}!|t$!#<$,OOfhQ2Mfg!|t&H!#:u5!v>,!tE$f~!{%<I!{%?HO2S3k!{%3k!{%2k!{%+g00fTp+01!tg$Np!xN'!xD$Ip!xI0!xb,!xS/!u&+!#6T$O3S3lfgO>!}O'o!sM$O2!u:%!sZ&!ud$3l!|S%7!tW&hA!|\eF!|\7!tl$O2S3mO3O9S3n!u]$!|b~!|bTQp+01Pp!wN0!|l,!#:g,!|b,D!yJ3!#:y$!|h%o!|h;mO3S3p!|h%pOMS3q!#4s1!v;'3qO6!}-%p+01A!}16J!}10!tr,@f~f}!sG$!|U,E!#E;%!#Q''!#Z\&!uC,!}47D!#;[$!}4'o!}45Q!}43!u{%2O2!#<8-OO!#\B+!%#J'!%5\'!s%+4!s8-4Q23O1S3r!%#N%3!%#d'O1S3t!s3/uO2S3vfk!~<&L!~<,!w>%!%3h~!%3hNp!z#5!~1,!x-,!~c,!#7|,!y},Df0O3OO!#iD$!sV+F!#iJ'!sU$f1!#iM&!#^K/!sP$f2!#^N$!~m'H!{/3Gf3!#?G+OO2!#5v5Hf4!#5v0!#3o&J!#3o-J!s]3If5!t$%!#3{+i]S3w!{b$!#=beM!#=b76O2S3x!#=b&T!#3~~!#3~RXp+01Wp+01Vp+01Up+0!#6,$!#4?2!#3~+K!vs3Jf6!#3{$y!#3{:xO3S3z!#3{$zOM!#3_-H!#3_5Q!#3_'S3{!tV1!#?N1Q!#31+LO2S3|p!#SQ0p!#^10|!#3z/K!#3z-S3}!sr,KO2S3~f{!#e|'!uQ$!#4$1XO1O2S40!#>9/6O2O2!#5:+ftOOfsQ3vfr!~{&S!#>9,3i212DBpB1121i224DLEN!s4$2i233DLO!s3$3i244DRNG!s4$4i254DATA!s4$5i262HW!s2$6!ui$!#3s~!#3sR!#:o;!#NS+!#D{+!#Dl,!#:r,Q1W!y[$!#3y0!s\$E!#3y/D!sP-!#4#8E!sH-!#4,,G!{63F!sN-!#43%N!#437G!sO/!#494I!#49-I!#4p3!t41!#4?+k1S41!#4?3g00lQS42!#4DC!%9;$Q1AO2S43!s`%mgS44!#4~D+01L!{z$rO1S45O7Q43!su+!se'Q2:O2f0g00o@!t[E2:g010US46Q1CQ29f1g0115f0Q1oO2O4O7i272x0i281fi291rn2001127000120128129!%@$%47!#6@$S!#6@~!#6@R!#6;1Tp!#CT9M!#6@+!#:54!xz/S48O2S49!v@$!s?+MO6!#60%G!#605P!#60+4:!tF1!#NS1PQ3~p!#5v;!#r%,!tw&!#5x,4;!#5x+JO2S4<fz!#l8&Q!u'%=!#5{2W!#5{$>!s}'oO2S4?!#NG-OOfrQ3vfq!#5w%R!#5w&g011RS4@Q1G!tU$!#C%-4!s5F!s>5cO1O1S4A!#CB,4B!s3,!s$9S4Cg0125S4DQ1GQ4CO2O3S4Eg012hS4Fg013TS4GQ4@Q1F!tx'aO1S4HO1S4IQ4D!s?&!t;$2O3!sQ'o!sA-AO1S4J!sD+3Q1PO1S4K!#F-,!uD+b!tn1LQ4DQ4KQ4L!ti%MO4S4N!s_$6O1S4OQ2Gg014FS4PQ1<Q!s+@g0153!%>f$4Qg015`S4RQ1<fsO2Q4QO4Q!s5%}O2S4S!s8-p!#Z\%4T!su'Q!s?%Q2J!sa&S4U!sT/OO2S4V!tQ1!sZ'4<!t=0p!#O#%4W!sO2fw!t&+XO4!sU/GO2S4Y!u]7!sa'{!sa+Z!tD&3~O2S4[!t[4?!sP+\!t1/FO2S4]!t'9y!sY+^!sW,@O2S4_!sQ3u!sQ+`O4!u;$2O!wk=!s\'|!s\+a!t/,PO2S4b!u64>!sR&!u3/NO2S4c!t&9z!t&+d!sW,AO2S4e!sQ3v!sQ+fO4S4g!t1'Q4:O2!u6>Q4;!xP4CO2S4h!t03x!t0+i!sS/EO2S4j!t&:=!zk1!xE$k!t#3t!t#+l!w>%O4frQ29!{l%6BS4mQ1;Q4?Q4?O3S4n!#PP6!#3{-!s%124O1S4o!}b1p!s51qO2S4r!s~4!t%$3tO1S4!%Qj+4tO2S4un010!s#$20000S4!#685O7g016oS4wQ1=Q1HO1S4x!uk$HQ4!vV$yO2Q1LQ4xg017IS4zQ10Q3!x:$yO3dS4{Q4wQ29g018KS4|O2S4}Q1L!s9&kS4~Q4EO1Q4|O3dS50Q!t:&Xg019kS51!#?g$52O1S53Q4RQ52Q46Q!s?$Q4NQ4OO4O2S54!tX%53g01:WS55!s~%54!s~$6g01;HS57!wZ%<eS58g01=mS59Q2G!|4=!s+%lQ4k!xv&jQ!#4'$b!yH4[!sH&hQ4i!|11HO2S5:!sW1!|{&Q3!}6$!~m$YQ4g!}mG!#6+$S5;!t0,QO2S5!z}50!}f-!#5w'ZQ4WQ!#5<-Q3{!|qA3}!{m+TQ4^O4Q!#4\9!#L1-!#O>,!#Ex0!sr+_Q!#4W&O4fsf0!#LJ72i2:1ypB012:!|b%Q!|]'g01?4S5=O3g01?YS5>Q1;Q3vg01@>S5?Q4K!sO$MO3O3S5@Q!sG'!#?Q&OO2S5AO3S5B!{t-101Q4!sk$iS5CQ4nQ3uQ4qQ4tQ4OQ4KQ4M!zd$AQ!},$5D!s4'tO2S5EO9O4Q4nQ29!{a%f0O2S5F!{[%Q4nf0O3S5GQ29Q5GQ!#V16!#HkF43!sP$!#H[HPQ!#HS$!#Fu%W!#Fu~!#FuR[p+01Zp+01Yp!#VF&!#G#+Sp!#VF'!#Fu+N!yw3M!#Fu/5!|}$I!#DR$5J!#Fx-S5K!~LFX!|/$QO4Q5:!~L$S5L!|y,SO2S5M!{e>p!#;[%5!s'$O!}c&P!|B$Z!~w1KO2S5Q!}1:_!s`&R!t'3!zu$!tU$TQ!#?/0JO2S5U!sj&5;!}e'S5VO4S5W!#3aDe!tB&X!sz,TO2S5Y!~G9!#Hj$[O1O2S5Z!#>[5RO2S5[!t54!#6K$S5\Q4jQ4dO4S5]!#4<'!#K\4T!#K\+5^!#4Y@!#K<-N!#K</5_!#4#'YQ4a!tt/IO2S5`!sw?5H!#4f,!#8/&O4S5aO4S5bfv!#4I$f1Q4rQ!#<J35cfu!#51%V!#ZU0;1KpB112;f1!#3#'g01BJS5dO3g01BjS5e!#:S$CHS5fQ5=g01DfS5gQ13!#J>$5hQ4@Q5hQ45Q4D!s/%O2O3S5iO2S5jO2!u?$LQ1<f!#\T&45O2S5kO3i2<1bpB012<S5lQ!t;$!wI-oQ5!#v=$5lQ4wQ1<Q5kO2!wj2Q4?O2S5m!sR&g01ENS5n!sd+6g01G3S5og01G[S5pQ5=Q5?Q5h!vz$i!#7F$qg01HGS5r!sD$h!s>%6!u-%Q5qQ5kQ1<eO3Q!#W|$5KQ!w?$4r!v{5Q!#OT8!#O34DQ2!#A|+5!#k`,!s9'tQ!#Nm$5t!vp%ug01IgS5vQ5p!#Nh+23O1S5w!#NE+!sq$!#N`820!sA&5iO4S5xQ4O!#4B85LQ!#3n'5P!zM&5kO2S5y!#3P&5QQ!~5'5aO4!$T@+!%o#1DQ!#D`15zO2S5{!zV7S5|Q4wQ!#Cp'5uO2S5}!#Cp&Q!#Ck$4rO2Q5}O3dQ!#CX&Q4~Q5u!#CS&Q4wQ!#C84!uf$!#C8$~!#C8&Q55!s^%5~O3dg01JSS60!zF$<Q58Q!#C%Gi!}N$QO4Q5`!#C%$5!#Ns1QQ5T!}x&R!{q$O2S61!~i$!~k/LO2S6!#3j0!#5e&!#7%+PO2O2S63!#6~$5QQ5]!#C@F!#9M$S6!t=-UO2S65!sJ-!#6]3\!#t{%!#6Z%!y&,R!#9I&S66!#6<=!%n6+!#69L!%n0/!#5O&5:Q5;O4Q!#9X'!sg9!#=20N!#=2+S67O2S68O2S69!#E$1!#D4%wQ5{fv!zR&W!#D50=1tpB012=!~k%f0O5g01L0S6:!~n'|g01MIS6;Q!#t5$[Q1JQ!&-K$Q1n!#:M+!uT,S6<g01N0S6=Q1!z`$1IQ2KQ1ng01NUS6>!sn%!sa,!#Cs$!#;@,!t2'!s{'!sH&!t1-?O<ftO4Q!t:$O7S6@!xF&Q1nQ1o!xV/g01O\S6A!wK&Q!#fy%op!#tp&!sW$1QO2S6B!s4'Mp!#o%$QO2O2!&3o$!s+%g01PMS6CQ1zQ26O2S6D!#g}$Q1zO2S6E!tO'6O!#hf$oQ27!si'S6F!s/'G!t8'!s\$Hg01Q5S6Ig01QQS6J!t,%f1O3pB0000i2>2Ha!ws$>S6KQ6HQ6I!t9'7!tq-!sF$LQ!to%1}O2S6MQ!td+1}!td+1~!td,N!s/'O!t#&!tO%1}!tO,!tI'P!tI0!sk,!tI'Qf1Q4wg01R5g01R[!uZ'O2Q6EeS6RO1S6SQ6Nf4Q!s3%TQ6F!xL$AQ1Wg01S<S6UO1Q1BQ6UO1g01ShS6VQ1Ag01TFS6WQ1Af2O2S6Xf1g01TdS6Y!{w%4S6Zg01UBS6[!s8$g01U`S6\g01VDS6]!s;'VoS6^g01WNS6_Q6_g01WnS6`g01XNS6a!t<%Y9S6b!s1&\S6c!tr$5O2S6dQ!s4&4!zQ+eO3S6fg01Z?S6gg01ZfS6hQ1AQ!s<$[IS6i!sY$oO2S6jO3O4g01[lS6kO7g01\LQ!tn&Q6`O2S6lg01\nf0f2!#Le$Q5d!#8-$29g01]`f0f2O2Q5d!#81$^!$2q$of1O3O4S6mi2?4__ffpB212?i2@8__varmap!s8$@i2A5__wit!s5$Ai2B4__x1!xX$Bi2C4__x2!s4$!&;c'!t1%]f0f!ui$nQ2BQ6n!#mG$3!xq$!#v1$Cf0!#4d2W!#Jp-p+01XO2i2D7__arith!tR$Di2E7__sat11!s7$Ei2F6!s7$9!s6$Fi2G!s6%8!s6$G!s<'H!s]&0!s7$H!sc'I!s=&2!s7$Ii2J4cstr!s4$Ji2K3HK!sX%K!uR&5IQ5JO3g01^kS6o!ue%!#3@$!#6d$pQ1A!#Pk~p+01R!#Pk0Y!#Pk~!#PkR!v'$\p!#Pu/!#pv6Sf0!#P5+!#?SE^Q4!#?1%5U!#?S$!#=Y+!#;Z&63!sH&yQ5;!#?I0MO2S6q!sW064!#?I2Q!#<g$\O4Q62Q66!#?FF!#A8$S6r!t:,VO2S6s!#=A8!#9n$]!#?F1!#Am&5X!#M@&!#?C=V!#?CUP!#?C7`Q5!#B&%!sg?!}]1O!#\H9!#Pc$!#?:%xQ5{fw!#?:%X!$A$-i2L1zpB012Lg01_GS6t!yG6!#W>+!yQ8p!$-h5Q67!th'Q45p!$E}4!$5;+!$F&2p!#vM'Q5!t&$@f~Q69!$Z$&!$+A&p+01]f:frfqQ!#@}'\!#@}6\!#@}0uQ!#@x3Q!#@s$\!sW-!#@s-\!#@s76?O<fuO4Q6uQ!#@^$]!#@^1!yn$Q!#@Y$P!#@Y1PO2Q!#@N1R!#@N5Q6DQ6GQ6KQ6LQ6MQ6OQ6PQ6QQ6SQ6NQ!#<|%WQ!#<q-Q!#<M%Q!#<C+a1S6v!#:N+^Q6_!s%$`Q6\!s=9aQ1AQ6jg01aUS6wQ!#;S$45O2S6xO4Q6kO7!scBxg01b<S6y!sc&1tO2S6z!sc&O7Q6lQ6m!#;5$!#;%$!#:x$!$H4&o!t=$Q1qQ45!sc$O2f!#8M$D!#9#$!#9D$!#9P-!#9E-!#9:$!#92$!#9'$O]Q2BQ6pQ1oO2f0O6i2M1!sT%MO4OBi2N3sf!s_%N!{|$;!#W:'Q4|O3g01bcS6{!#c;~!#c;+O!#9N0V!#9N~!#9NR!~v7!~l8!#c;+M!#4j2L!#c;/6|O2!$'/5!#:$Cf!#`B&Q4Y!#RU%[!#6?=!tX$!#6#5!#O:25\Q5O!#R;%!#^W'a!#^9-!#:%85R!#QV+!#9c7Z!#9c1<Q5V!#9U=S!#9UUM!#9U6!#S0%Q!#q=2!sg16|!sX-!#p3&O4O4fuQ4uft!#9;%U!#`S-Q6o!#Fm$Q29Q29p-0f0Q6Ig01cBS6}n0112<!#aA&i2O1e!|j$Og01c_Q4|f0O6Q6}Q6{Q6}f0O!#D+$MO!#FK$;!sf&1!#nW$f0O!#EB$;i2P2b!~n%POBQ!$DilL!$Di6!zT+2S6~!$Do&!$5U~!$5U~BQ49!$DN76~O3S70!xr$70!$DN0GQ!$5#b4;Q!$4X%!$4M$!$4;+!~w%!w$'!$[f0!$4E;O7O3!ya%!#Ls$!yF%3!s+$4!s+$5!s+$6!t'$!uX&!$Br~!$BrQ!#6-1!vv,!#Aa+!x-,!#Ak,!$A,/TQ1Af1f0O3!$Bv0!s`$I!$Bv/!s_&f2f1!sT$!$Bz8I!sL&3!$P'$!$B~-!$K64!sR&4f!sP$O!$C&%RO!$C&6K!sS&5f4!sS%!$C-4MO!$C-,!#8~6!sg$6f5!t<'!$C2'1d!#H[$p!{L+f7f6f4!#j]%=!xn$?O1S71O1S72g01e]S73!vL&VQ5_!#Di'4Q4RQ71!t<$!&P,$>f7!#:6%!si$4!tK$3g01fb!v]%f8f7g01g!#S}$v!tT$!t|&8f7O3f4O5O5!sO$O1Q5e!sM$]!uW/f9f8O3S75O2S76!#7g+!sG$LQ1Af0!sX+f9O2S77!#\{$78O!{Y%L!s~2f8O2S79!sq6Q1]!&\y%!#G9$7:Q!sl-!#Gs']!#Gs6]!#Gs/7;!#Gs;]!sW-!#Gs-]!#Gs<vO4Q7;!#Gs%^!#Gs1^!#Gs,Q!#Gs1Q!#Gs4S!#Gs[A!#Gv4W!|s$O2S7<!#G{&!#FzAb!s+-d!#F~&!vU,=O3S7>Q7=O3Q6g!sO4!xF$?O3S7@!#H9'!#GR8!#[D$!xH/Q7:!xa/!xX$!sv$A!#[9&!#[3&fBO2!#<;%!#GwYQ76g01geS7B!{%+O6!#QZ475O3O2S7CQ!sO$!s;-!}U%AQ7C!u1$9!#b[$3!zC,^!zC7^!zC1D!zC<^!sW-!zC/^!zC=wO4Q7D!zC&_!zC2_!zC%@g01iHS7EQ1Af;O2S7F!sO-Q7F!zj-S!zj2S!zj5U!zjn!z`,g01ihS7G!#O]VQ6wQ6d!z:&S7HQ2NQ6_O1Q7HO8!zJFp!uV%!|B%I!#hA,Bf0!v@$!vX$DO2O1f8!#Cw%!zBNi2Q5cstr!#D+$Q!zQ0!vw%77O2S7JeQ7J!z2%f;f:O3!|4'!#6v,!s>$!|8$!{|&:O2!#Gf,!#|[&!#OR~+01Ug01jLS7Kf<!tK-!#Oc+\!#E@~!#E@R`!{q$!|V$p!#bB&!#[o7!#Oc+S!~s3R!wE&<f;O3S7L!#3#$MO!$c>%f;O2O2f;!$St,P!#M45!&T++S7N!tK1!#Fo,!sP$!#Oe+TO2S7!sE$!#]&;!$k5/!#Mp,!&Tb/S7P!s{,SO2S7Qp!$w3,!s]$7MO2S7R!$T;2`!#4g$S!#F~/7L!s|%Tp!#Gf6OOf{Q3vfz!#G,%!&U/'Q4E!$CM$!#S3EaQ4Y!#OC$6qQ!$Oj0XO2S7!#zv97Q!#c''QQ5!$A/%b!#QE9j!#eY$7V!sc'OO2S7!$P=2Q7T!#Rc+!$B9'6r!#d5&!#fkF]!t8&!$6j,YO2S7!$6j37SO!$6X4WO2S7Z!s{4!#iM$S7[Q5UQ5RO4S7!$8p'Q7N!#T4@7P!vG'62Q6!t=$!$O?8Q7RO!$#;0!#Sm%{!$C%/7T!$L`$7]!$5m77^!x}5O7Q4{Q50Q56Q57Q!$+oL5;Q5:!#UP%c!y3%7!$+o37W!uU0!#Wg$!sJ/7!$+X3U!#Wa-!#iC;f=f<O3S7_!{j%`!ww-bQ7\!x}G!{@%S7!$T4,ZO2S7b!tK9!}@%aO!#Z,/!{h+7V!{R/!#YY/!#4,+ZO!#Z;TT!#Z;66qQ6r!{o/!vMCp+01SQ7_!#le0!|J-O4f|f0f{!y5&\!$+x-pB!$J&37TQ5=O3Q5@Q!$IA37^Q5CQ7]!$I<55DQ!$H~%7]Q29Q!$Ht+!s|%`!z}$f0O3!t<$!sA-!xo5?f>!#O;%!sZ+!#e=~!#e='YQ7Kf@!#<d7`!#<d~!#<dRdp+01cp+01b!zw$p!#<n/!#qi,!#<d+W!yI3V!w2&@f?O3S7c!#<d$!%AP'f?O2O2f?!#eQH5XQ5Q!z7&<!#9D1\O2S7e!{3>!tm$!zx,4VQ7VO!#v|/!sb25`!~=&f!sm3X!#3gB7c!#3[$g!~F,!#ez'7a!}3'!#3iE5U!tR&h!u`,]O2S7i!tM9!#3i$d!#3i0!s`+[O2S7!$^v3!#7&%S7kQ4cQ7[!#4/?]!#4/UW!#gD7bQ7X!#jZBQ7d!#4a,!#8P&O4O4p+01@Q5cf~!#3v%!&\J-3!$Ho2!~_:>f=!~_-S7lQ5dO3!$8[&oO2!#I4&oQ5mO3S7mdS7nQ7m!#XG%5!#]b$!$0?%jiS7o!$H+%!t:5Af@!{b%p!y1%qf0O2S7r!tA$!#XW$f1Q1of0!#QY$29Q!st+!y^$1oO2S7s!tq%!$,P$7q!tN+Q7o!$vW%S7t!sz/0Q7pg01kFS7u!s1%llS7vQ7p!#RQ+e!#RQ6e!#RQ0w!#RQ;e!sW-!#RQ-e!#RQ<~O4Q7w!#RQ%f!#RQ1f!#R&,Y!#R&1Y!#R&4[!#R&CC!'6t&:O1S7xO2S7y!$:Q+7xO!$:Q'yQ1z!s7$S7z!$:\'7{!s/'|!$:\/7x!$:\37}!$:\/!sk,!$:\%7~!#S`87{f7!$:L$80!$:L,!yR$6Ug01nFS81g01o2S82!$9#$o[S83!s1$20D!sR$`!ws'84g020eS85!s>$J!s%-KO1O1S86O1S87!sS%8O3Q!s{$Q!sV%87O2S89!s4&1KO2S8:O3O3g021NS8;O2!tf%Q81!s_'8!s/'3!s+$4!sq'6O2S8<!t/2!z'+S8=Q!t%%O3Q!s~%!#V[$!#g+$!#^K&VQ1A!s+'Xf3!$#T&O4f!sC+!s8%f3!#^x%3O2S8>O4S8?O4!#_#'!#W@Wd!#^m,!$=$${O2S8@Q7=O3!#^j&!#WS'!#XJ[8@!srh!tp%!w<$A!u/,8@Q7?!t|i8AQ6yg022:S8BQ1AQ7?Q13Q1|!w{$!t/2!$+097H!w:EyQ!t,,;O3S8C!$'L'O8!s$%!#[\@!s+$Ci2R4__x!#5c$RQ!|f,!#iW'f!#Yr0!#\4$!yV$D!sL&3Q1]f4!#a^%S8EQ1qf4!%Mt/of4O2!s=%7z!#4:2!s+2!$@P'!s+$Rf0Q2L!#Ak2dQ2CO!tR$FQ2DfBfCfDfHO7!#]L$i2S!$?\%3!s7$S!#]]L!sV%i2T!sg&4!s7$T!#]e-O2O2S8G!#9{-7!$->$S8H!#9s$!va&V!#9p+1f0O2S8I!sF&!vU$2f1O3S8J!#6;%8!$A8%!#sA$S8L!sd,2f!~j$M!sd$S8!$JK%Q8N!wG'f!w?$O!s>%g022]!t@%f1n20!#JY&12!s-%0i2U1m!x_$Ui2V1n!s1$VS8P!u/&8!$`N$U!s+$VS8Q!$Dz0fCf!%Lw$8R!$Fk%S8S!#>G%!s9$O3S8TQ!$0b~!$0b-]Q7KfD!#JK7d!#JK~!#JKRhp+01gp+01fp+01ep!#JU/!#`O,!#JK+[!{^3Z!wH&DfCO3S8!&{Y$8!%y<'fCO2O2fC!#JKH7VQ4V!#Dh%5!#JK1`O2S8W!#EO=!tm$!#EQ+5MQ7f!#T]0!sb26q!#Gk$8!#W43\!|`%!$kU9!ux%8U!#GA,O4Q!#[l4!#Lf%S8ZQ5<Q7a!#J\G4c!s[&[!uq,aO2S8\!t[9!#B^$h!#J\9_O2S8!$y;36!sO%S8^Q5[Q7kO4S8_!#J_=a!#J_U[!#J_65YQ7hO4Q!$GP+!sg78VO!#K92!#J_+DQ4rp!%bL$Op+01c!$3'0!#GE&h!#GE6h!#GE/8`!#GE;h!sW-!#GE-h!#GE;p+01BO4Q8`!#GH%i!#GH1i!#GH,\!#GH1\!#GH4^!#rLYp-0!#8:&!#Cu1<!#Cu3=O3Q8:O3S8aO3S8b!#CU1!#CS8!#C<%2Q7<O4f2!s=46!#^K$!#CF^8@Q6gQ6j!#A2g@!#D:3OO2S8c!#D:rc!sr&S8d!su'g023=S8e!sc7f4O6!#AINW4__p!$40$W!xR-!#=4$!%fg%!#=Y$Q1]f1!#AV52O2S8ff5!#@pEWf0Q6}Q2DQ2Lf:fBfCO6!#@V$!#@EQ!#@-'!s-$;!s+$M!s2-!s8+!$G+,7lQ4|O3Q!#Tc9Q7r!sF$!#T,9s!sc%!#Sr5t!s]/0Q7pQ!#Ah,8H!s^%!#A]18I!$H`%23aS8gQ8J!'sh'8hQ8gQ8LO!#WW&8M!sR$S8i!#AB&i!sH$O!sY'g024:!#A;>!#eH$!s+$0S8j!t[&8h!wZ$:!s+$0S8kQ8S!t#$T!$2C%<Q5fQ5=Q5gQ!$zA'1!'e71!s%+|O1S8l!$tP,8mO1S8nO1S8o!$zu%8o!#G\$pO2S8qO!$zu5!#Qm,r!vr&<S8s!$zu58!'%l$8s!$zu%8rO!$zu,5m!sG'!$ze$!s3$6Q5oQ!$z[18pO3O3S8tQ!$zV'!s9$!$zV&8tQ8r!$zV/!#Ci~+01^Q7KfE!#Ci7e!#Ci~!#CiRip!#Cn4!#gE1!#Cn$!#Ci+\!#Ci2[!#Ci%EfDO3S8!&3U$8v!#Ci'DO2O2fDOMO6S8w!#@k<!s+$7XQ4b!#Ci%s!#Ci$!#@i+!#>L&8Y!#>n/!#sk4!#AT&!#C9+]!#C9$x!#?z9!#C9$u!#C91UQ8_O4O4S8y!#BuB!#Em$S8z!#B;+bO2S8{!t?9!#>3,!t>,!#F='8X!#Eu&S8|O4S8}!#BZ;b!#BZ,S8~!tl:!#B]3\!$#j/9!%?H&S91Q65Q8Z!#F/7!#Bc/v!#C=,!#F<$S92!#Bf+EQ4up+01D!#Bf%d!%+CJ!%q@-4!s%<8n!#4R,93O!%+`294!s955!%+s%9!%0e$96Q!%+n114!'qs$97O1S98!%+[+!st$!%+v8!tJ$2O3Q8pO4S99!$%y/!yM/8}Q!we291!vp&8rO2S9:!w=+!vf'S9!xQ$!$+l'!%K/,!%J#,9<O2S9=!w38O7!%+r/96O2S9>O!%+r1uO2Q9>!%+r296!%+r@!ub$O4O2S9?O!%+r,!s^$9?O3dQ!%+mR7aQ5<!yj%7Z!~[&{!zD38x!~}&!zf%O4Q7!$+t0!}:'!~[,^!#K`-!#{U;fFfEO3S9@!~d2YQ8|!wU%A!~dC!#4h$S9B!~d,cO2S9C!tK9!~d%j!~d2!#5E&8[!#57+S9D!~a<c!~a/9E!ti:!~a4]!~a1F!~a+GQ61Q8^!#Rx5!vY<!#3Y$9@!$#01!#PK%9H!~v,FQ!zi%E!zi&e!$#:3=!#=D$f0O5!#=B%8wQ!{p'!{N:Q!%aNG!%TN7!#401!s+-!#A>$S9I!|w'J!#3T-K!#3e0!s$5S9L!#3w&!%_p$9MQ4FQ!%aQ/!t9%6O1S9N!sZ%O!#3a,K!#3|/!#4?/J!sA,!%aK/DQ!t}'O1S9P!%aA%9P!tO%!xM$R!#4Q%!vq'!$'H-90Q8rO3S9S!#3z3!v:/!vs1!%W{0!uy1TO2S9U!ss7!wM4!&&0+S9VO1S9WO1S9X!s;,YO2S9Z!$4+19[!#5OGMO2S9\!#5O19=O2Q9\!#5O3M!#5OAR!#5O']!#5O/MO1Q9]O3d!$5J8!#3E-9DQ!}`29GQ9:!},+!|A0f0!|@A!$0T&9S!%Rz%9=Q!%S>'9QO3O3!s?-AO3!$0j19[Q5CQ9SQ9<Q9TQ9Y!$0j%9Q!#X+%9TO2!s1'YO2O9O4Q9SQ!$0z49F!yV$!$0z=]p+01!'=$0!sX+!#eS~!#eS'bQ7KfI!#Hh7i!#Hh~!#HhRmp+01lp+01kp+01jp!#eb4!$1C$!#Hh+`!#792_Q1!#eG$9^!#H\'HO2O2fH!#eGIhQ5!#H:%7b!#eG1eO2S9_!#8o=!ta$!#8\+7UQ8!$,_$!$-h+!sb15!%_b$S9`!sm3a!#=WC!#eD2!$2U&9BQ6s!|e$O!$0iEM!tO&!$=T,fO2S9!$=T?mO!#e38dO2S9!$BX3!#@o%S9dQ7ZQ8!$=r@f!#e0U`!#=n0e!wF'9:Q8zO4Q7j!sj?9^!wx,!#B@'!#48&IQ!%R~&9UQ!#712p!&E`$Op!#dO$!#eL+i2X2K2pB112X!$168!u-$^!~s4S9f!$14/!#W[:!s%~!s%N!#KY-!s$~!s$$S9gO!$48&9g!$2q%!#Je$hO3S9idS9jQ9i!#^^%9hQ!#^#+!$4>1!wB$a!wB,S9k!yO%lf0O2S9m!$4<09g!$4<6!y|$9gO2S9n!$4<-9l!tG/f0!sJ&o!$4<09kQ7u!s+$vQ9k!#kk+n!#kk6n!#kk/9p!#kk;!sW/!#kk-nO!#kk>HO4Q9p!#kk%o!#kk1oO!#kk+b!#kk1b!#kk4d!#kkB7yQ7|Q7}Q!$2c<Q80!#k}0A!$0wE9O3S9q!#lH,!$0_8!#l018?f1Q6X!#kdD!#i9+!$-P^D!x2+r!$-U,c!$-U-S9s!t8D!$,f8!#jt95O6S9t!$jUGdQ9rO3Q6w!$-4,3Q25O1O3S9u!$-9'!#m3cy!$ck+!$04B!#n#E7>O!%5-F7>Q6yQ!$0PY!s+$R!#n'3AQ8fQ!#m|,3!$jf&1Vf5!|#$]f2f3!$v/'!$<P$!s7$!%6''!$0e$!~=,v!sM%9v!$0TS!#nh'!$x#'nO2S9!&oc%fVO2S9x!#Ag2m!#U`%WfV!$x+$S9y!sa$fLfMfPfdO!%Iz$!#oO$!$0tS!s+$!$0i49z!#6P-9k!#5|%{!#6H$8PQ!$-N$]p+01!'Pp,S9|Q9gf!zN$}!#8[&|Q9gO3S9~!$-L~!$-L/fQ7KfM!#Gw7m!#Gw~!#GwQ21p+020p+0!x|&p!#H%/!#j#,!#Gw+d!y63cQ1l!y,$:0!#Gw'LO2O2fL!#GwH8[Q7!$N~$!#DV+^O2S:1!#H+1iO2S:2!#C0=p!#E8%:3!#H/'eQ9`!#\10!se26s!#ER$:4!sp3eO2S:5O2S:6!#E29xO!#hx6!sR+!#JE%S:7Q7bQ9B!#H>G7Z!s[&8!uo,jO2S:9!tS92K!x7$!#H>9h!#GJ2QQ65!t/&:Q7jQ9dO4S:;!#H>=j!#H>Ud!#H>/:<!#H>,9aO4Q8!&&C?:0!#H>+7YQ8z!#H>-MQ9Up!%7s$Op+01l!$-K721!#A^521!#A^/:=!#A^:21!sW-!#A^,!w,%!#A^;KO4Q:=!#A^$22!#A^022!#A^,e!#A^1e!#A^4g!$-K\!#AO>9qQ8b!#A'B!$,v01Q8>O4f3!#A=G!#?+Fe!%&=+i!tb$gO2!$,+I!#BDD!#AT[!#A9Ie!#A9'!#@~6!#BA96!$-7&!#?2Ti2Y4__p!#]k$Y!xL4!%'&$:Q9gO3Q8DQ8EQ1Vf6!#?@%3f4!#?@'f8!#>fR!s+$Y!$-V$9wQ9xQ!#>7&:!#>9$O9!#>7,!$-`ZX!s+$M!s2-!s8+012X!#>B%9f!$,C$!#O$:9m!$-`0!#NQ/9n!$-`-!#N>-9o!$-`09kQ!#?_,9{!s^%8jQ8kQ9}Q8gQ9~!$+q-:3!$+q35O1!$+B%!#5Y+3S:>O2S:?O!$+G'=!&Iw$:@Q1=Q71Q:@Q!%:S'mf0!#4l'!#7>%g024[S:AQ1>Q1;g025FS:B!s1&oS:CQ1>g026MS:Df0O1O4O3S:EO2S:FQ2Oi2Z2bsn101!$/`$21112Z00!t'+7MS:!&RT$>fNO2O1S:HO2S:I!$-%':J!$-%1!#86$:?O2O2Q!sD%72Q!%<P4MO2S:KQ7!t`$LO2Q72Q1LQ!up-f0Q!tt$!tn6:IO3i2[1o!tT$[!tQ&:GQ:KO1S:M!vm&:@Q61Q!t|,Q4wQ:@!#9K%:!tP$NO2Q!v^'Q!vY$Q!vT$Q:DQ:L!vP%g028`!t%$O6!wU,lQ:<!wV,fE!+AQ3Q:3O2!v$'5n!v7-6!#h2%:3!$0f+:>O3S:OO3S:Pg02:A!sD$h!s>$!z9%:@g02;b!tM,P!#9i'71Q:E!uZ$ZS:QO5S:RQ:NO3e!u|&!s5$Q:@!$1K~!$1K/gQ7KfN!#Fh7n!#Fh~!#FhR2!#Fm5!#gp1!#Fm$!#Fh+eQ8FO2Q2LO2fMOMO6S:S!#C@<!s+$8zQ7!#gB%8]!#F<$!#C>+!#@y&:6!#@i%iQ9aO4O4S:T!#}j2!#D+&!#Ed+f!#B%$U!#Ai22I!#EY,\Q:;!sx%V!#E=B!$p@%:W!#D[+kO2S:X!#Br8!#@S,!t>,!#H[':!#H8'S:YO4S:Z!#D};k!#D},S:[!tl9!#E$4e!#E$-!tP&S:\Q9:Q:7!#HL7!sj/8FO2S:]!#E''!#H\$S:^!#E-+NQ9Zp!%SL$Op!#Nf$!#|6B!#xS4!s8/DQ4HO1S:_!#c/3:`!s95a!#{^%:a!#8~$bg02=Cg02=oQ4|!#{55!sk$!sQ$c!#|',DQ!#{{%:d!sQ-_!sQ%Q:>O5S:e!$0^/!y@/:ZQ!wX2:\Q:I!w$+!vN'S:f!vQ%!wh&!#|Y-!#z;'O2S:g!vp8O7S:h!#z&/:bO2S:iO!#z&1ZO2Q:i!#z&2:b!#z&@!uW$O4O2S:jO!#z&,!s^$:jO3dg02>[Q10!t_'!tl%!#7Q%5Q:OO3!#6p':QQ:HQ!#zX$1Xg02@?S:kQ1@O!tA$!s1$g02@hg02AQ!w8$<Q:cf0!}4=!s+$9BQ7!$='%8W!&Gr$:lQ!}5,!{,':!}_'mQ:1!wP$O4S:nQ!$/f+!wo%W!#372g!|p%o!|d:!$1Z,OfNO3S:pO!#s5/8{Q:Y!t<%q!#3SB!#RG&!%wD,lO2S:!%wD>23!#3S1!#6#&:8!#5q&S:tO4S:u!#3S;l!#3S/v!tl9!#3S4f!#3S5Q9:Q::!$AQ7!vV:!#4E$:!'^j$:w!sp,!#S]'x!#Qo%5p+01O!$#V&ZQ5AO3!|O%2O!sC%nO4!$$G%0!$%Y%:hO2S:yf0g02BAQ:yO1O;!#=j%:SQ!}8'!|q:!$>PK!#4f614Q97!#4G&z!#4Z4{!s95|!#4m&|!#4B$}!$>F/!$18-!sd$!$18+!#4V/z!sA,5hQ1z!#Go&!$mi$:~O4S;0!#4lM!xq>e!&4|%S;1!w}'!#5?3S;2O4S;3!#5B8!#5E$WO1S;!$AO+2S;5!#5J9!#5G0}O2S;6!#5G1:gO2Q;6!#5G3}!#5G@!v2$O4O2S;7!#5G/}O1Q;7!$>t>!~9/:uQ!|Q;61!~?%;!#?}&!#JK'OO2O1S;9O2S;!|O,!{`'!{^%!v1%N!v1&n!$:<5!$Q4$:5!#GL,~O3O3S;;Q;1g02C]S;!u6$;;!#HK35O2!&:9&;1Q5r!sn$h!sh$!#H\%!x[&6!$;D':SQ!xE'!wv:Q!&M>D!|@1!|R5!s+%8mO1S;=!|;-;>!|N4;?!s95@!|a&;@!{d$;A!|a0!&uK-!sd$!$Gq,NQ3r!#Q<$!sF&>!|f1NQ;=O1S;B!|n&;B!t0%CO4S;D!%K75!#Ev7!#Ea4!w_+8FQ!,Da%5!uB%E!|y%F!#F%5Q2OQ;2!#Bb&!#?74!|k1G!|kG;AO2S;H!|k2;5O2Q;H!|k3;A!|kBD!|k+I!|k/!s^$;I!$HaD!#=B7:oQ;8!#<S-!}=H!#:h7z!#:c-!}:4S;J!}=+G!}=J]!}=,;C!}=%KQ;FQ!}8&K!}84]O2Q!xR%Q;F!}8$]!yn$C!}8$Q8F!sD%6O5!#To$g02D;Q:HQ!#X`-!$^%+7K!t#&!#3]$L!#=D-S;M!#U;-!v,+!sZ+:!xf$!sW/NO2Q5og02EXS;O!tE$OO3S;Pg02FDQ:H!#T+01<Q;PQ;N!$]q~!$]q2hQ7K!,?r/!#SL+o!#SL~!#SLR3!#SQ5!$<C6i!#SL+fQ:wO!#rv&NO2S;QO2fNOMO6S;R!|8H!#3m::w!yn$S;S!#F65S;T!#3c%!{gC!#89ED!s8<97O1S;UO1S;V!#7j4W!s95X!#7}&X!#6s$YQ5vQ;O!#7b%!&^h-!sd$!$Kr8!t:$!#O8%4S;Z!%[k;!#Jq-:m!v_&;MO2!#Jh%Q9CQ!vG/S;[!vJ%!#@|5!uf%!u\0S;\O2S;]!#3_9!#7<0YO2S;^!#7<2GO2Q;^!#7<3Y!#7<AZ!#7<'_!#7</YO1Q;_!$XwV9dQ7!%]y$Q8\!#NO$;`Q:!${}3:o!#AB%aQ61Q::!ve%!$?z0!#Lw&!ve%!~@$O2S;bO2S;c!{6<!#Jz1fQ2SO3O2S;d!{N&e!{N/9CQ:tO4S;f!#yJD!$Y:%;gQ!#N^'mO2S;h!tZ9!#N^$4!#N^1!y^+W!#Q@&S;i!#y/=!+I6+O!#y/Kg!#:n1!#ED1P!#ED$jO2Q:!~J&!sy>;!%LD,!#~G'O4S;k!~p%PQ!zx%O!zx&o!#;Y8;OQ;9!#Uk$;M!$Y9,;RQ!|<'!{h:!#3`3!#3Q-!#Dd1!s%=!';T-!s$3S;l!s95m!#3i&m!#3i$ng02G!#[l'!$e?,!sc$!#3h&3Q!#4u$oQ4JQ4DQ!s/$!sg%pO2S;q!#3k%!uj'5{!~T:S;r!~W1nO2S;s!~W3]O2Q;s!~W4n!~WBq!~W+t!~W0nO1Q;t!$V#;!s+/!~5/;a!yI0!#?a+j!#?,0O2!~I-!}%'!y_+!$VL$!y^=:!#UR%;]Q5?Q;o!s2$p!$VC${g02HOQ;\Q5zQ;oQ;p!$#Y%5zO2O5O4Q!&fD$;RQ;r!#uQ$fOQ!&Wd~!&Wd$iQ7KfP!#?z620!#?z~!#?zR4!#@#4!$47$!#@#2!#?z+g!~y$!#?z%OO2S;uO2S;vfO!&X2:!yI@!&0B-!y@C!|E&!yA77!#y}$!$-B+3!$-B63!$-B/;!%V-;23!sW-!$-B-3O!$-B>MO4S;xQ;!%V4%24!$-E14!tE%y!$-H%!$,}$S;z!$-K+g!$-K4i!$-K5S;{!&%AK!$-E-a!$-:;Z!$,s`eQ6gQ7!%P-3!%QmLe!$-N%;EO2!$H='!$'xHQ1!%2z/7A!%2z'1!%MR$!sz%!$'64!&ev4oQ2lO3!{D+XO2fOO!%L0$!&2'Z!$,<$;QQ;S!$%|';u!#41~!#41%jQ7KfQ!{U/|!#44,1!#44~!#44R5!#494!$AJ,!#49,!#44+h!x%3gQ2W!#Cw$}!x-+PO2S;~O2S<0fP!&eXF9`Q7!&RV%8{!#yy$!#Cm+!#A\&;c!#B=-!#Ad%!&OH$:!$?K$!$bd1!#Dh&!#FO+iO2O2S<1!s{,!sG-f0!#F$/cQ;i!#X30!s+6Q!#HM&S<2!#E}+nO2S<3!t38!#4@%5!#E}1!#7M&:rQ8]Q::O4S<4!#E}=n!#E}Uh!#E}@QO2O1S<5O2Q:8!#Hy$!sy>;}O2S<6!#F$'!#~U&O!#do%Q!#9&%P!#9&$20!#9&5!&Ch';u!ti$!#3T'!z,-f0O2Q;~O2!z>=!#rn$Q!&Yv,3S<7!xX%!&D7424!#:?64!#:?/<9!#:?;4!sW-!#:?-4!#:??NO4Q<9!#:<%5!#:<1!tB$!#:9%h!$A[1h!#:64j!&<N^!&D=5Z!&D3I!&yD$!&Cb'!$@e'?O3O3Q6e!$@l$!&CjI!#984!xb%!%_]$1!zh&f1O2Q!&Cq+!#94'2rp+021O2!#8p_;dfF!&C9';v!#O3+!#R02!yw%P!yw/!|V$3!{$&<8Q!#9M~!#9M$kQ7KfR!zc/:!#9M,2!#9M~!#9MR6!#9R5!$Sv1!#9R$f0fQ!#8mGaQ7i!#3o$9C!#8m$!#6]+!#4L&<1!#8m4<:!#8m$8!#7y$!%2=0!#7X&!#8m+j!#6M-!#5F&2]!#8c,_Q<!$R-Ge!tZ-!up$O!$td9!~a%6!#8]0!#;B';gQ8W!#:|&!#8Z:o!#8ZUi!#8Z@RO!$Nx$:W!#[m4!$#B@hQ2Z!%1s0!$+/'!#8i&R!#8i%Q!#8i%1!#Jm6!#@-:!$Z\7!#fL7!t\%<7fPQ;|p!${q0p+01bQ<5p!&D%4!&-9-;bp!&D6'Q<6p!&y&L26fOp!&Br'g02IkfQfHO2O]Q<0!&qd$\3DP!#4p$\Q;ef0!%RZ%MQ;Lg02KPfOQ!#LC2;yQ;zQ!#KKM!&Mf;!$P7Q!%qMH!&ue,S<;!#KT'<;!&M}GuQ1VQ7IQ1qf1!&ux%!#JZ-f0fYfP!#8B`O2O6O4OBOB!s6$NOB!s2,!s+$!$NWA!&l+9!sJ%P!sr2!%W,A!&lx:!sr'i2]3ZL!s;%]i2^3ZL!&P0$^i2_2ZL!s2$_i2`2ER!s2$`i2a3RD!sX%a!&mYmP!&mY8TQ1Af7f6O3S<<O2S<=!&m`&!'\@~!'\@~!'\@=<<O3O2S<>O!+3R8<=O3S<!$L|$<?!&n&0KQ5^!t:1!&N_1T!'+J%!+Kt7p!&MV0Q5_Q5Nf~!+g%'!ta$2JQ5Z!#78/<<O2!+@k0OOfvQ3v!'Vz8!&n9Gi2b2d!sD%!'Uz$O!%\U$i2c1l!$R#$c!{7%2112L12cfhfFfBf6f2f0O6Q59!zOhG!+Gs:CO2S<@!zE'N!zE~!zET!+:\6!&T`7!zE,E!zE3!y#%!#<M$!zD9@O3S<A!zD%AOMf0O7f0i2d2HP!ww$di2e3ms'!s3$eO:pB2121i2f3_H!#<j$f!xq%!xG%n201100001012!s/$!%at%!#4r$3!sLCi2g4DPOS!s4$g!sTEh3_H6!s3$h!sS'1!tO?4!tuH5!tGEi3_H!{K%i!sSEj3_H!{~%j!sSEk3_H!|Y%k!sSEl3_H!|n%l!sSEm3_H!}g%m!vKCi2n3_H!s3%n!t$Eo2_H!s2$o!sR?2!sR$p4ROO!w-%pi2q3FR!s3%q!s+$6i2r2H!#OU$ri2s2HK!s2$si2t2fc!s2$ti2u1F!s1$ui2v2t!xp%vi2w2t!w[%wi2x2t!w:%xi2y2t!vq%yi2z4s11v!s4$zi2{4s10!s4%{i2|3s5!s3%|i2}3s4!s3%}i2~2a!{U%~i302a!t@$30i312a!t@$31i322a!t@$32i332a!t@$33i342a!wj$34i352a!wI$35i362a!v`$36i372t!sJ%7i382t!sJ%8i392t!sJ%9i3:2ra!s2$:i3;2d!}J$3;!td$<i3<2dp!s8$<i3=4file!s4$=!sF$9i3>4rsa!uF$3>i3?2t!sT%?i3@2g!s2%@i3A3sp!t?%Ai3B2lo!s2$!wV%Ui3C1s!s7$Ci3D3m!xo%3Di3E4s0st!s4$Ei3F1!wo$3Fi3G1k!s1$Gg02M1!#6[?!#7b6!#6q~!#6q0Q1ROFei3H5GZBU!yt$3Ho").
Qed.

End CaseR.
