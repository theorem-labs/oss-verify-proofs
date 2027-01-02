(* SPDX-License-Identifier: MIT *)

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.Contracts.Command Require ErrorTable.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.Contracts.Command Require Read.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac Bytes ITree Nodes SysStep FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzRead.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzP Require Import GzCall GzOpenKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness HarnessPro HarnessDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzH Require Import HarnessKit.
Import ITree.Exc.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_HarnessCaseR () := KReplay.lz_vm "#&ODC99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only2Gz;GzContracts;gzseek_stmt!t/i3Lib5Image5psegs!u,x7!sc$pcI47Corelib4Init9Datatypes3nat00I45stdpp9bitvector;definitions2bv00K!sh+7Numbers7BinNums1N02!sD=8positive!sKI3!tx<6option00I!tX=Z!sD/!sf24list00I!w,k6GzDefs4gzst00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!u~G1!u>25Peano2le!wP/!x:72!sEA!s~4Logic2eq00C56Stdlib6ZArith6BinInt1Z6modulo!xp>Z02!{{jGzH;HarnessDefs6hworldK!xCA2!}Hm2FP4frm0!uEy5croom!wI83and!xJ>!u_%1!{D=prod00!#3Kw5ownedC!#3&?7Z_to_bv!y[<3ad!siB;bv_unsigned!z&@3!u\x3gzf!#7&xmode_ok!t'x6api!t&l!}45cells!|lm3Mem8bytes_at!v-l5GzRel8gz_!t%$!|2,5Lists7ListDef6Forall!#5?=2le!z7@1!s`>!uEm!#9O&zlen!|]=pow!t@i4Spec5Monad5implM!#3j<bool0!#5qlM9M!z'&P8run_op_p!uJt1MC!#;W;fstI!|Gl:GzioDecode3gop!vFn!t%/;dec_op_body!~Sy7at_joi!z9>sub!vr=snd!#36l6MState2MS!szm5Frame3mkR!#A#<of_n!#4Oj!v~32jt!#=|;!#Fb&!#@_i6Common8PropExec7seg_rom!#4Yk9GzEnvLaws8env_laws!t&v;law_mem_inv!t,v7law_stk!t%v=!t%%ack_sep!w=wlaw_perm!u3{own_write!u3|ush!xC{po!w:w?law_frame_local!t1v>!t1,refl!u;~me_trans!u;~me_mono!u;~me_above!u;{client!}yz@!t0-!|xn!#H=&7!#67o!#B7,9implM_ev!#^Nm4Exec3!syp8StepFast;sf_evt_st!x5n5GzOps5gbi!#A,j!s{%Lib6!#bP$!#Be<le!#Be,!#LY03nt!#6Sl!#KV%8SEEK_CUR!v[r4gre!#AH<!#W~$!#N7<3ltbK!#cDC1!#Vx@D!#Wc%_obligation_1K!#``?5Instr5instr05!sRG;branch_cond0!t+B!#af&4tree02!sSO1!#E3C1!#c2H6bv_eqbK!#af:!sm<?!s<2>!s}$!sE+:fetch_wor!#`e=bool02!t0Z8is_ecallI!x1M!#f?B!#N<$C:d!s-$_any!#4Qu8sf_cong!y4<!uoB>machine_result01I!snY=!sn'state!v:C3Sem2w0!|qA6bv_add!z9I4sex!#8Qv<sf_!}<&pc!z;B1C!{_78eq_ind_r!tli!#N_26!vC$i!viA9bv_!#dT$!#<gmStepD!#eT&_!#5f&!wxD3Sem5alu64!#6,Galuop01!v[y8alu!v]$!#7`M8!}|~T!#ANq8evt_doneC4!#;S%9micromega;ZifyClasses7rew_iff!sMB5mkrel!#<G24Znat5Nat2Z6inj_le!sH>9is_nonneg!t:69SatDivModCZ_mod!sP&!sW'!#=g:>pow_po!t#'!#p:74True!#fF=:pow!sf9!~D,:comparison!sp>7!sL%eI!uV5:ZM!vu,!s\$!xQ$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula04!sh6=Ring!uA+7!sQ'0C!su;5eKind!#gL<uni!t\?4ki!#A7$!tXK!sQ77EnvRing5PExpr!vt8!sI22!t?D3Op2!t;G4!sIE!#Bc<!v<%1!v{<8B!um&C!z0@CZ!sT$Checker_sound!sXA=!sX0C!y`<4find!#;B76!#;B$C:!#5+gGzH<!#dD%CaseR5!s+$7c4_tail!{2F5!x?I!#x{{!#q5i3GzH:!v#&Kit9gzw_small!uUI5!zKE7!x<89False_!~$5!sE%5!sE$!$#w3!#6~-1!uwm!xx06rd_op!#J}Z=ov_read!#xZ$!{N+!#R~$4List:!#xV$_inv!sE7?!sE,!zI$!xUx:zlen_cons1!#pY;6length!{qF!#@Tm3Mem;ro_!#};p!xR47WHENCES!#@2A;!#@Y%_rev!#H^8!sC%fl!soB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#B8Dapp!#Z:;map!zU8!x]%_map!w;z:whences_ro!#uQ<to!#uQp!#zZ,7!tN&!#Zk<eqb!{1m7ZBridgeBinr64!$2y'_lit!t3u6zr_litK!#<r?!#DV/!#?wD5Psatz06!sOK!#@#>3Pol!#BSE!sp&2!u>N!#`&<6eqb_eq!#4oE3!~;83not!#Hh<eqb_neq!#VPIzext!#S]@:bv_extract!$1{=N!#^6L6BvBase@le!#6L%to_word!#7Sp3zxb!sxqAzext!v%'!u1$!#T^x9b_add!#[1}load_goal!#UgM6!sRHmsiz!#A7l!u-/?sf_install!u6$I!#YuC4core00K!sOJ!#f|I9bvmap_se!wcw7sf!#zvm!$-d3v_auipc!#4F<shiftl!uOm4!uO$!#^|6_r!#`ZDconc!#<`j!v&4b!v&%!{hN!$3By5v_mul!#>9<mul!#bID7mul_div!}[Iul!#bK|5m_mu!#3_NB!tVy6v_srli!{RBr!#etM7!twy8alu!ty$!vRN9!vR}ubw!}PA8bv_swrap!#iwH32!w%N2!szFlow3!}Az6w!uv$!wON=!wO}l!y$J!vX%3!z[~slli!u^|and!}[=4land!u|N:!u|~!tw$!#uQ:!$89m!#8n5add!#;Ly!#rx%!{XN!w%j!#T23;byte_all_eq!#U\67forall!$1P<seq!y^<=mod_pos_bound!#N6E6!$fL8or!$Q4k!#Jr%=!#\>&_rea!#h,23Nat3!xkl!tA'2wa!vc;6firstn!sE;5skipn!#J#M3!u0m!$9e/pair_eq1!t,~_eq2!#l@~R6c4_mid!#gn73a!#rh$!#d/9!#wI-2!sLH3!$r:=N0!$,yA5bv_eq!t6H!#iqm!#g;&Pro8zxb!#Svm!$V729case!$ywm!#oy1<zrd_keep_law!t0{i!t0r3GzR?GzRead!$}A-gets!$}An!t465rd_ok!$^F<ap!#g,m;Gzio!xy&:h_vla_openK!t/x8vla_init!#5nk!$fi/4vsz1!yvl6!w]%6!xb%!w8y;!w8%close!$DwA!$tq,_in_range!#c=Dmodulu!$pvm!$cj%!$]kk3Lib7SysStep=stk_lo!$0n%K!#3/v5gz_fn0Q!u3m!$go%<!#m[/!#IE;of_N!#s&A9and_morph!#thBeq_iff!xJs:munch!#_lm!t%,5!t%$!u#twmono!u#y!t%$!x=<8eqb_spe!%4s<7reflect!$8W>di!}^$!#^?<div!uOm9LiaTuning9zify_done!#J-E7!#D9~R6al496n!x,s9stk_carve!%3b9x!#L<n4Step8rw_cellsI!uBmCells4cell00K!s}x5!#U-77f_equal!$7Z;sym!zt<9add_assoc!w$i!#Ul5sub!t&y7alu!t+}5v_lu!#\>y5b_lu!#dwN!$\{N7!#RWM4!$6cY<write_to_mem!#|>Q=Z_to_!#|C&!~7m!#Ry'@!#w%,store!t2vAsf!t&%8_direct!#4PrA!#4P&_cb_sp!$-ro!u<+=sf_addr_ztobv!t/v6!t/$!#XNm!#5e$;!v2'!%:Xl!t&+8!w6u!x?$7zhandle!s}r5zsize!u{s:!z9%!t%q!t~$>!{>+bou!%2In3Tac5dfac!x#sD!$v?%!~N%_cbytes!#=wx1!#3K{!u2%!|<u5c!z=w6c!#8jq!z92!$|Uq!#3?&ell_up!$elr4ztg!{:n3Mem3le!$JQq!$F;&!t#qTac?!}+&tx_introK!t+p4ibnd!},o3Tac5ib!|xp3Tac9!u}+!zunFrame6inside!t}q4zins!syq=!#X?$!#EO$h!t&q:zins!#DZr!v}%;!#XE$!%1OrTac;stk!v,'!#IiF!%#f/3!$~BLlt!$No<6ltb_l!$Meu9zb!$u:&!#R565proj2!teAg!w6r!#<;,plit_CB!$:k=ax!#TZ8iff!#T>6!$pb,7inj_iff!sI+5!sH$8PeanoNa!#|[+!siBadd!$Wq>@!%Ki$_!$UE$_!$#{=8max_spec!vmq7sum!$Vhm!{{'mk_CB_!%\en!#x20!xt,app_eli!x:?8inj_suc!$Ea<7add_0_r!#U6M!$$;v:sf!$2:$MR!t+v7sf_b!#@Sl!wW1?!wW+CB_le!#b|m3ArrAu8arr_of_!t5'!t-q5!t-$!#6>m!#q[%!ze,!$fGq!#T2,!t,,!$4w69app_nil!%/Qj!xe2>vla_non!#\5&!#]^X6ms!#]X$!#9Z:!#DInMem5wr_at!#388Z2Nat2i!$5s7m!%_5>!sC/!#8{6!sc6!#8{2!t-?8min!#8N$!$i'=ap!$iJ7=!sE&!$6n%!xwkP6GzCall!%3w+!{L%!#|]$!t4h!%m,'5fp_o!#wes<!#FL%eake!#p_s7out!#IJp!#JI%sub_fp!$gkJ5!sOK7!$zbD5!xDl!&-\1_ro!%cVj!$6n26gz_low!u0|post!t'|!%RDl!$5S66rd_arr!xfE6!#5M<opp!utyat_fi!#f#k!ut:buf!%M09x!$p`==mod_neg!#dk%!#8D'!#IR$PreOmega1Z;div_0_r_ext!sL>mod!sL'!$rOM!#EWm!$0e%6ret_pc!x=x5keeps!~@y5hroomK!$Je9!%~n&2!sGC1!$'<~R<!%cg$carryX!#8ar?stk!#GD|!#FD+of_!#GP$!#@w=!#Mb&!uZs9stk_mer!#?Aj!%d2,4mr!$poj!%e04!t%l!#4r6<gzfread!$GLp!$Cm,9vsz_!t1$!~ul!$Cr%7!u1&!}+~eR8c19!%?p%!#`%Q2!$J2;4negb!#4xl!%9E,6zxb_wz!}tq9u8ro!$[6%!#J949nth_erro!%Dz+4Bool!s'$=negb_true!%Q?/!sG,>!sG$f!%?i$ff!#6?~R<!$S>'_rd".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Local Lemma zerrmsg_mapped : ErrorTable.mapped (seg_rom psegs) 185872.
Proof. vm_compute. reflexivity. Qed.

Local Lemma zerrmsg_entry (m : mem) (idx : Z) : 0 <= idx < 10 ->
  exists bs, ov_read_bytes psegs m (wz (185872 + 8 * idx)) 8 = Some bs.
Proof.
  intros I.
  destruct (ErrorTable.entry (seg_rom psegs) 185872 m idx zerrmsg_mapped
    ltac:(lia) ltac:(lia) I) as (bs & L & B).
  pose proof (Mem.bytes_at_ov_read psegs m (185872 + 8 * idx) bs 0 8 B ltac:(lia)) as R.
  rewrite Z.add_0_r in R. eexists. exact R.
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
  bytes_at psegs m dp (gz_bytes (b :: e :: d2)) ->
  ov_read_bytes psegs m (wz (dp + 1)) 1 = Some [Z_to_bv 8 e].
Proof.
  intros m dp b e d2 DATA.
  exact (u8ro_read psegs _ dp (gz_bytes (b :: e :: d2)) 1 (Z_to_bv 8 e) _ DATA eq_refl ltac:(lia) eq_refl).
Qed.

(** A function of a byte checked on all 256 bytes. *)
Lemma byte_all_eq : forall (f g : Z -> Z),
  forallb (fun x => f x =? g x) (map Z.of_nat (seq 0 256)) = true -> forall x, 0 <= x < 256 -> f x = g x.
Proof.
  intros f g H x Hx. rewrite forallb_forall in H.
  assert (Hk : In x (map Z.of_nat (seq 0 256))).
  { apply in_map_iff. exists (Z.to_nat x). split; [lia|]. apply in_seq. lia. }
  apply Z.eqb_eq. exact (H x Hk).
Qed.

(** gzio_fuzzer's [whences] = {SEEK_CUR, SEEK_SET, SEEK_END, 18, 0}, the int table at 0x107c8 in rodata. *)
Definition WHENCES : list byte := map (Z_to_bv 8) [1; 0; 0; 0; 0; 0; 0; 0; 2; 0; 0; 0; 18; 0; 0; 0; 0; 0; 0; 0].

Lemma whences_ro : ro_bytes psegs 67568 WHENCES.
Proof. cbn [WHENCES map ro_bytes]. unfold ro_byte. repeat split; vm_compute; reflexivity. Qed.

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
Let gzf_local := @HarnessKit.gzf_local St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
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
Let join_gen := @HarnessKit.join_gen St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let join_stop := @HarnessKit.join_stop St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let gzf_after := @HarnessKit.gzf_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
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
Let hroom_after := @HarnessKit.hroom_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hw_call_pre := @HarnessKit.hw_call_pre St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.

(** The join with the world unchanged (a case with no call, or a leaf call that touches no memory), after the
    bytes [pre] of the input were decoded. *)
Lemma r_join_same : forall (k : nat) c s0st m00 lo sp0 gp tp rsav s m (r : option G) file dp pre rest
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v s4v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) -> frm0 fc ->
  croom k r ->
  at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest (r, false) s
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (dp + zlen pre)) s3v s4v (wz 26) s11v (wz (zlen rest)) (wz (Z.of_nat k))
             (wz 79) (wz (bv_unsigned sp0 + -144)) (wz 0x10788) t3 t4 t5 t6)
        F (wz loop_join) fc None m (seg_rom psegs)).
Proof.
  intros until fc. intros HW FC ROOM.
  pose proof HW as (_ & _ & ENV & GZF & MOK & API & _).
  pose proof LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & L_frefl & _).
  exact (join_gen k c s0st m00 lo sp0 gp tp rsav s m r file dp pre rest s m r file ra t0 t1 t2 a0 a1 a2 a3 a4 a5
           a6 a7 s3v s4v s11v t3 t4 t5 t6 F fc HW (L_frefl _ _ _ _ _) ENV GZF MOK API FC (room_k _ _ ROOM)).
Qed.

(** Case 25, zError(err): a leaf call reading [z_errmsg] (index [2 - err], or 9 out of range); no model effect. *)
Lemma case25 :
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 25.
Proof.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    HK HB HW FRM ROOM.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & DATA & DRNG & _ & DPOS & DLO & DLEN & _).
  change (wz (jt 25)) with (wz 93028).
  destruct d' as [|e d2].
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op].
    rewrite GRET. apply implM_ret.
    change (zlen (@nil Z)) with 0.
    destruct (zerrmsg_entry m 2 ltac:(lia)) as [bs HR].
    change (ov_read_bytes psegs m (wz 185888) 8 = Some bs) in HR.
    run_until 94020. apply evt_done.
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
    assert (DP2 : dp + zlen (b :: e :: d2) - zlen d2 = dp + zlen [b; e])
      by (rewrite ZL; change (zlen [b; e]) with 2; lia).
    rewrite DP2.
    assert (EC : e = 0 \/ e = 1 \/ e = 2 \/ 3 <= e) by lia.
    (* z_errmsg[2 - err] for err in 0..2, z_errmsg[9] otherwise *)
    destruct EC as [->|[->|[->|E3]]].
    + destruct (zerrmsg_entry m 2 ltac:(lia)) as [bs HR].
    change (ov_read_bytes psegs m (wz 185888) 8 = Some bs) in HR.
      run_until 94020. apply evt_done.
      replace (zlen (b :: 0 :: d2) + -2) with (zlen d2) by lia.
      eapply (r_join_same k c s0st m00 lo sp0 gp tp rsav s m r file dp [b; 0] d2); [exact HW | exact FRM | exact ROOM].
    + destruct (zerrmsg_entry m 1 ltac:(lia)) as [bs HR].
    change (ov_read_bytes psegs m (wz 185880) 8 = Some bs) in HR.
      run_until 94020. apply evt_done.
      replace (zlen (b :: 1 :: d2) + -2) with (zlen d2) by lia.
      eapply (r_join_same k c s0st m00 lo sp0 gp tp rsav s m r file dp [b; 1] d2); [exact HW | exact FRM | exact ROOM].
    + destruct (zerrmsg_entry m 0 ltac:(lia)) as [bs HR].
    change (ov_read_bytes psegs m (wz 185872) 8 = Some bs) in HR.
      run_until 94020. apply evt_done.
      replace (zlen (b :: 2 :: d2) + -2) with (zlen d2) by lia.
      eapply (r_join_same k c s0st m00 lo sp0 gp tp rsav s m r file dp [b; 2] d2); [exact HW | exact FRM | exact ROOM].
    + destruct (zerrmsg_entry m 9 ltac:(lia)) as [bs HR].
    change (ov_read_bytes psegs m (wz 185944) 8 = Some bs) in HR.
      do 8 step.
      rewrite (zxb_byte e) by lia. rewrite (swrap32_small (e + -3)) by lia.
      if_cases K3; zify_cond K3; [exfalso; lia|].
      run_until 94020. apply evt_done.
      replace (zlen (b :: e :: d2) + -2) with (zlen d2) by lia.
      eapply (r_join_same k c s0st m00 lo sp0 gp tp rsav s m r file dp [b; e] d2); [exact HW | exact FRM | exact ROOM].
Qed.

(** Case 16 from 0x16bf8: gzbuffer(file, size); a negative result ends the call. *)
Lemma c16_tail : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre rest : list Z) sz
    (ra t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s4v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  gzbuffer_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) -> frm0 fc ->
  croom k r -> 0 <= sz < 256 ->
  implM psegs (gbind gops (gzbuffer gops r sz) (fun x => match x with (f, rr) => gret gops (f, rr <? 0) end))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest)
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0 (wz sz) a2 a3 a4 a5 a6 a7
             (wz (dp + zlen pre)) (wz dp) s4v (wz 26) s11v (wz (zlen rest)) (wz (Z.of_nat k))
             (wz 79) (wz (bv_unsigned sp0 + -144)) (wz 67464) t3 t4 t5 t6)
        F (wz 0x16cb0) fc None m (seg_rom psegs)).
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
  replace (ret_pc (wz 93368)) with (wz 93368) by (apply bv_eq; vm_compute; reflexivity).
  cbv beta iota. rewrite GRET. apply implM_ret.
  step. if_cases K; zify_cond K.
  - apply (proj2 (gzw_sign rr RNG')) in K.
    replace (rr <? 0) with true by (symmetry; apply Z.ltb_lt; exact K).
    run_until 94456. apply evt_done.
    eapply (join_stop k c s0st m00 lo sp0 gp tp rsav s m r file dp pre rest s' m' r' file);
      [exact HW | exact FRAME' | exact ENV' | exact GZF' | exact MOK' | exact API' | exact FRM' | exact ROOM'].
  - pose proof (proj1 (gzw_sign rr RNG') K) as K'.
    replace (rr <? 0) with false by (symmetry; apply Z.ltb_ge; exact K').
    run_until 94020. apply evt_done.
    eapply (join_gen k c s0st m00 lo sp0 gp tp rsav s m r file dp pre rest s' m' r' file);
      [exact HW | exact FRAME' | exact ENV' | exact GZF' | exact MOK' | exact API' | exact FRM' | exact ROOM'].
Qed.

(** Case 16, gzbuffer(file, size): [size] the operand byte with its low bit set, or 128. *)
Lemma case16 :
  gzbuffer_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 16.
Proof.
  intros GZBUF.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    HK HB HW FRM ROOM.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & DATA & DRNG & _ & DPOS & DLO & DLEN & _).
  change (wz (jt 16)) with (wz 92712).
  eapply implM_evt; [| intros ms' HP; exact HP].
  destruct d' as [|e d2].
  - cbn [dec_op_body byte_map fst snd run_op_p run_op].
    change (zlen (@nil Z)) with 0.
    run_until 0x16cb0. apply evt_done.
    replace (dp + zlen [b] - 0) with (dp + zlen [b]) by lia.
    eapply (c16_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b] [] 128); try assumption; lia.
  - cbn [dec_op_body byte_map fst snd run_op_p run_op].
    pose proof (rd_op1 _ _ _ _ _ DATA) as RD1.
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as ER. cbv beta in ER.
    assert (ZL : zlen (b :: e :: d2) = zlen d2 + 2) by (rewrite !zlen_cons1; lia).
    assert (ZL0 : 0 <= zlen d2) by (unfold zlen; lia).
    assert (ZL1 : zlen (e :: d2) = zlen d2 + 1) by apply zlen_cons1.
    step. if_cases K; zify_cond K; try (exfalso; rewrite ?unsigned_lit in K by lia; lia).
    run_until 0x16cb0. apply evt_done.
    rewrite (zxb_byte e) by lia.
    replace (zlen (b :: e :: d2) + -2) with (zlen d2) by lia.
    assert (DP2 : dp + zlen (b :: e :: d2) - zlen d2 = dp + zlen [b; e])
      by (rewrite ZL; change (zlen [b; e]) with 2; lia).
    rewrite DP2.
    eapply (c16_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; e] d2 (Z.lor e 1)); try assumption.
    exact (lor1_byte e ER).
Qed.

(** Case 4 from 0x16c10: gzseek(file, offset, whence); a negative result ends the call. *)
Lemma c4_tail : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre rest : list Z) off w
    (ra t0 t1 t2 a0 a1v a2v a3 a4 a5 a6 a7 s4v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  gzseek_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) -> frm0 fc ->
  croom k r -> 1 <= off <= 256 -> 0 <= w <= 18 -> a1v = gzw off -> a2v = gzw w ->
  implM psegs (gbind gops (gzseek gops r off w) (fun x => match x with (f, rr) => gret gops (f, rr <? 0) end))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest)
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0 a1v a2v a3 a4 a5 a6 a7
             (wz (dp + zlen pre)) (wz dp) s4v (wz 26) s11v (wz (zlen rest)) (wz (Z.of_nat k))
             (wz 79) (wz (bv_unsigned sp0 + -144)) (wz 67464) t3 t4 t5 t6)
        F (wz 0x16cc8) fc None m (seg_rom psegs)).
Proof.
  intros until fc. intros GZSEEK HW FRM ROOM HOFF HW5 A1 A2.
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzseek HW) as (ENV & GZF & STKB & AL).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply igb; [eapply (GZSEEK r file off w ltac:(unfold POS_MAX; lia) ltac:(unfold in_int; lia)
                         (gz_room_mono r (Z.of_nat k * 2 ^ 61 + 2 ^ 32) (Z.max off 0)
                            ltac:(assert (0 <= 2 ^ 61) by (apply Z.pow_nonneg; lia); nia) (proj1 ROOM))
                         (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW) (croom_low _ _ ROOM));
               [ exact ENV | split; [split; [exact GZF | reflexivity] | split; [exact A1 | exact A2]]
               | exact STKB | exact AL | exact FRM ] |].
  intros [r' rr] s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & (RES' & RNG' & STEP' & API')).
  subst ms'. cbn [fst snd] in ENV', RES', RNG', STEP', API'.
  pose proof (gzf_after _ _ _ _ _ _ (r', rr) _ _ GZF RES' STEP') as GZF'. cbn [fst] in GZF'.
  pose proof (mode_after _ _ _ _ _ _ _ _ GZF GZF' STEP' (hw_mode _ _ _ _ _ _ _ _ _ _ _ _ _ HW)) as MOK'.
  pose proof (hroom_after _ _ _ _ _ _ _ _ _ GZF GZF' STEP' ltac:(lia) ROOM) as ROOM'.
  destruct RES' as [A0 _]. cbn [snd] in A0. subst a0'.
  replace (ret_pc (wz 93392)) with (wz 93392) by (apply bv_eq; vm_compute; reflexivity).
  cbv beta iota. rewrite GRET. apply implM_ret.
  step. if_cases K; zify_cond K.
  - apply (proj2 (gzw_sign rr RNG')) in K.
    replace (rr <? 0) with true by (symmetry; apply Z.ltb_lt; exact K).
    run_until 94456. apply evt_done.
    eapply (join_stop k c s0st m00 lo sp0 gp tp rsav s m r file dp pre rest s' m' r' file);
      [exact HW | exact FRAME' | exact ENV' | exact GZF' | exact MOK' | exact API' | exact FRM' | exact ROOM'].
  - pose proof (proj1 (gzw_sign rr RNG') K) as K'.
    replace (rr <? 0) with false by (symmetry; apply Z.ltb_ge; exact K').
    run_until 94020. apply evt_done.
    eapply (join_gen k c s0st m00 lo sp0 gp tp rsav s m r file dp pre rest s' m' r' file);
      [exact HW | exact FRAME' | exact ENV' | exact GZF' | exact MOK' | exact API' | exact FRM' | exact ROOM'].
Qed.

(** Case 4 from 0x16a68, with the operand byte decoded and [whence] loaded: the offset is the next byte plus 1 when
    8 bytes are left after the operand, else 1. *)
Lemma c4_mid : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp b e d2 w
    (ra t0 t1 t2 a0 a1 a2v a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  gzseek_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (b :: e :: d2) -> frm0 fc ->
  croom k r -> 0 <= w <= 18 -> a2v = gzw w ->
  implM psegs (gbind gops (gzseek gops r (if 8 <=? zlen d2 then nth 0 d2 0 + 1 else 1) w)
                 (fun x => match x with (f, rr) => gret gops (f, rr <? 0) end))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen [b; e]) d2)
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 a2v a3 a4 a5 a6 a7
             (wz (dp + 1)) (wz dp) s4v (wz 26) (wz (zlen (b :: e :: d2))) (wz (zlen (e :: d2))) (wz (Z.of_nat k))
             (wz 79) (wz (bv_unsigned sp0 + -144)) (wz 67464) t3 t4 t5 t6)
        F (wz 0x16b20) fc None m (seg_rom psegs)).
Proof.
  intros until fc. intros GZSEEK HW FRM ROOM HW5 A2.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & DATA & DRNG & _ & DPOS & DLO & DLEN & _).
  assert (ZL : zlen (b :: e :: d2) = zlen d2 + 2) by (rewrite !zlen_cons1; lia).
  assert (ZL0 : 0 <= zlen d2) by (unfold zlen; lia).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 4 step.
  if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  - replace (8 <=? zlen d2) with false by (symmetry; apply Z.leb_gt; lia).
    run_until 0x16cc8. apply evt_done.
    replace (zlen (b :: e :: d2) + -2) with (zlen d2) by lia.
    eapply (c4_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; e] d2 1 w); try assumption; try lia.
    rewrite gzw_small by lia. reflexivity.
  - destruct d2 as [|f d3]; [exfalso; change (zlen (@nil Z)) with 0 in *; lia|].
    pose proof (u8ro_read psegs _ dp (gz_bytes (b :: e :: f :: d3)) 2 (Z_to_bv 8 f) _ DATA eq_refl ltac:(lia) eq_refl)
      as RD2.
    pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail DRNG))) as FR. cbv beta in FR.
    replace (8 <=? zlen (f :: d3)) with true by (symmetry; apply Z.leb_le; lia).
    cbn [nth].
    run_until 0x16cc8. apply evt_done.
    rewrite (zxb_byte f) by lia.
    replace (zlen (b :: e :: f :: d3) + -2) with (zlen (f :: d3)) by lia.
    eapply (c4_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; e] (f :: d3) (f + 1) w); try assumption;
      try lia.
    rewrite gzw_small by lia. reflexivity.
Qed.

(** Case 4, gzseek(file, offset, whence): [whence] from the table at 0x107c8 by the operand byte mod 5 (SEEK_CUR
    with no operand), [offset] the next byte plus 1 when 8 bytes are left, else 1. *)
Lemma case4 :
  gzseek_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 4.
Proof.
  ltac2:(KReplay.run1z (kr_t_HarnessCaseR ()) [] "#4-ap%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp'2p'3g0000g001QS10p,2Stp,3ptrp,2DSp,2ISp,2Clp,4gopsg002gp,8stack_ofp,4addrp,3zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&7dblocksp,7i!s0'3envp,5frameODg004DS11!tK&2Stg004cS12g005FS13g005dS14Q!s%1g006IS15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g006nS1=Q12Q13Q!sP%>O1S1?O1pB1000S1@!tM$Q1@g007PS1AQ1<!s%%g007nS1BQ1<O1Q1=g008N!v]3O3O1S1CQ1A!s%'BQ1AO1!sl+!s%Mg009eQ!uq$:QS1D!uh$!u`&EO1S1FQ1<O2!uD'!ud$GO1S1Hg00;6S1IfRg00;PS1Jg00;oS1KO1O2g00<NS1LQ1Ag00<hS1MfEg00=HS1N!t3$D!s+'!t<&OO1S1P!s2%QO2Q1NQ!w2%RO3g00=fS1S!yc@!yL%8GZ_STACK!yWsp,6clientfSfRfQfNfMfKfJfPfOfIfHfGg00?CS1TQ1AfFfEO3S1UOOg00?cf3O1g00A5!u23fVfKO5f2Q!uR~!uRPVfUfTfQfP!uV$SfRfLfKfJQ!uM%IfHO3S1V!uM$BQS1W!sn%fWfVfUg00BlS1Xg00CLS1Y!uC%Q1AO2O1S1ZfQfOfRO7Q1W!tG'!s_$TfUfSfQQ1XQ1Y!{8%!sX%[!sR&!t1&TfSg00ClS1\!vF5!uY5fMO6g00EGS1]Q1;g00EmS1^g00FJS1_Q1;fQO2S1`g00G4S1a!~U2Q!{g%bO1S1cO1!s$%S1dO2O2S1e!uB+g00GRS1fQ!#5C;!#5#ifTfSfLfMOB!tD%HkS1g!yh4MO4!sE%JHS1h!sE=KdS1ifSfQfNO3!s9%MAS1jQ10fSfKg00NXS1k!xh&JfIO3S1lO1!sf'P0S1m!#4-&!s7$QS1ng00PmS1of0O2S1pg00QKS1qf0Q!~U&4Q1:!vg%rO1S1s!vl%ti201xpB0120S1uQ1l!tb$!zV,WfTQ1e!te$QgS1v!tD$lO2S1wO5Q1WQ1qQ1ofKO2!s3$nQ1^fKQ1wO2fR!s:&qQ1wg00S<S1x!t\'!#4&%y!s6$D!s%-!s?&z!s,%{O1S1|O2S1}!t/-Q1^fR!}L-!#4c%4!s%=!ui$~!yb'!s$,S20O2Q1`!t'&L!uT$MQ1`!sw$8O1S21O2Q1oO3!tI$`Q1xQ!u+3EO1S22O1S23!s|$2S24O2!s$?g00SYS25!#:+%0!}5$Cg00U0S26O2S27g00UPS28g00VmS29!sQ$O1!{J6gopsp,4h!s,$5gfuelfNg00X@S2:g00X]S2;!#:H&g00Z8S2<Q1RfJO2S2=O3O9fUg00[YS2>!#5c~!#5cLYfXfWfV!#8?%PfOg00]7S2?Q1^fLQ!zD&!|-$KfJO3S2@O2S2AO2!sB%g00]TS2BQ!uo,Q2=O3S2CO2O2Q2COMg00^1S2Dg00_ES2EfIQ1]Q1;!yv$_Q1;fRO2S2FQ!#4#$!tV$HfGfFfR!sO%fMO2fEfDfCfBfAf@f?f>!si+fL!y:$5O1!t?$!sW%LO2f=!sI'QO2S2G!s4&2AO2S2H!sB'v!~X$O2S2I!sc'g00`YS2JfYO1!s:'!|K46O1S2KO1S2L!{H&2S2M!uN,2FQ!#6l1!sT%N!{v,O!t~,!|c1D!s21!s%+9!sb,P!|m3O2S2Qf<f;f:f9OOf8!uB+a9Q1R!sG%Rf7g00bRS2SQ1<O1S2TfTg00c4S2UQ10O1O7O7f0!#:,%!y2$Q1ZfSfQfT!#:s0ZfYfWfXfVfTQ!#:c0ZfWfVQ!#:^IPO6!xz3TO2S2V!xz&S2WfRfU!t-$Q!#9v~!#9v&WfVfOfPOB!t?$!#9q4PO4!s@$h!s@<ifVfTfQO3!s4$jQ10fVfNQ!#9]'MfLO3S2X!#9]%Q!#9X%uQ2X!#8_1ZfWQ2WfN!}<&2XO2S2Y!#8Z-N!#8Z-NQ2YO2fU!#8Z'2YQ!#7s3U!#7s020O2Q2V!#7;12VQ!#73/2VQ!#6fB!y2/[fZfX!y6$U!y22[!yh%!y2IQ!y25UO2S2Z!y2+[fSfV!y2~!y22XfWfPfQ!y2<Q!y2<!s@'ifWfUfR!y2/WfO!y2,NfMO3S2\!y25\!y22[fXQ2[fO!y2'\O2S2]!y2/O!y2/OQ2]O2fV!y2,]!y25V!y27Z!y23Z!y22Z!y2BQ!#<k,27Q28Q!#<QRRQ2:!#9V/<Q1RfNO2S2^O3O9fYQ!#<=~!#<=N]f\!{e$W!#K+%SQ!#<8$P!#<8/OfNO3S2_O2S2`!#<8&Q!#<31^O3S2a!v`%aOMQ2DQ2EfM!{y3VO2S2b!#<%&UfT!#L<$fV!#;P%QO2!#Nz$fF!#<1&!#<%+P!#<%5PO2fAQ!#;v+`O2S2c!#;v/!wA$d!#:['2Jf]O1O2Q!#;G/bQ!#;$%2Q!#=H$f=OOf<Q2Rf;Q2TfXQ!#9j1!#3D%]f\fZf[fYfW!#3D1^f[fZ!#3DJT!#3D4XO2S2e!#3D'ffVfY!#3D~!#3D0[fZfSfT!#3D;T!#3D;!s@'ifZfXfU!#3D-ZfR!#3D+QfPO3S2g!#3D4g!#3D1^f[Q2ffR!z8'gO2S2h!#3D-R!#3D-RQ2hO2fY!#3D+h!#3D4Y!#3D6e!#3D2e!#3D1e!#3DB!xl+_f\f[!xlKU!xl5YO2S2i!xl+jfWfZ!xl~!xl2\f[fTfU!xl<U!xl<!s@'i!{z$V!xl/[fS!xl,RfQO3S2k!xl5k!xl2_f\Q2jfS!xl'kO2S2l!xl/S!xl/SQ2lO2fZ!xl,l!xl5Z!xl7i!xl3i!xl2i!xl@!#90dV!#907RO2S2mO3O9f]!#90~!#90Oaf`f_!#59$!#HG%!#90$T!#90/SfRO3S2nO2S2o!#90:mO3S2p!v`%p!#90'Q!{w3ZO2S2q!#90&YfXfPfOfNfZ!#8W%UO2fM!#9D%!#98%!#90+T!#905TO2fE!#90,oO2S2r!#90/!wA$s!#90-a!#904q!#90,!#OZ%OOf@Q2Rf?Q2Tf\Q!#Kt6af^f]!~~KW!~~5[O2!v&,\!~x~!~x2_f^fWfX!~x<X!~x<!s@'if^f\fY!~x/^fV!~x,UfTO3S2t!~x5t!~x2bf_!v53\O2S2u!v8'V!z0'tO2S2v!#3:-V!#3:-VQ2vO2f]!#3:+v!#3:4]!#3:6u!#3:2u!#3:1u!#3:@!w|~!w|/`f_fXfY!w|<Y!w|<!s@'if_f]fZ!w|/_fW!w|,VfUO3S2w!w|5w!w|2cf`!w|3]O2S2x!w|'W!w|'wO2S2y!w|/W!w|/WQ2yO2f^!w|,y!w|5^!w|7x!w|3x!w|2x!w|>!#86dZ!#867VO2S2zO3O9fa!#86~!#86Oefdfcfb!~U$]f\f[!#86%X!#86/WfVO3S2{O2S2|!#86:zO3S2}!v`%}!#86'U!xz3^O2S2~!xz']f\fTfSfRf^!#7]%Y!#_Y%OfN!#8>&!#86+X!#865XO2fI!#86,|O2S30!#86/VO2S31!#86-e!#864~!#86,!#Kg%OOfDQ2RfCQ2Tf`!#860!~6~!~6,bfafZf[!~6<\!~6<!s@'ifbf`f]!~6/bfZ!~6,YfXO3S32!~6432!~62ffc!x:3`O2S33!x:'Z!y-&32O2S34!~6/Z!~6/ZQ34O2fa!~6+34!~65a!~6633!~6233!~6133!~6?!va9]!va<!s@'ifcfaf^!va/cf[!va,ZfYO3S35!va55!va2gfd!va3aO2S36!va'[!va'5O2S37!va/[!va/[Q37O2fb!va,7!va5b!va76!va36!va26!va<!#5od^!#5o7ZO2S38O3O9fe!#5o~!#5oOifhfgfffc!}:$`f_!#5o%\!#5o/[fZO3S39O2S3:!#5o938O3S3;!v`$3;!#5o'Y!xx3bO2S3<!xx'af`!#or%b!#5>%]!#YG%!#p&'fN!#5o+\!#5o5\O2fM!#5o+3:O2S3=!#5o/!wA$>!#5o-i!#5o33<!#5o,!#HN%OOfHQ2RfGQ2Tfd!#5o2!|s5_!|s<`!|s+ffdfa!|s/ff^!|s,]f\O3S3?!|s5?!|s2jfg!vy3dO2S3@!vy'^!|s'?O2S3A!|s/^!|s/^Q3AO2fe!|s,A!|s5e!|s7@!|s3@!|s2@!|s=!vE9a!vE+gfefb!vE/gf_!vE,^f]O3S3B!vE5B!vE2kfh!vE3eO2S3C!vE'_!vE'BO2S3D!vE/_!vE/_Q3DO2ff!vE,D!vE5f!vE7C!vE3C!vE2C!vE:!#48db!#487^O2S3EO3O9fi!#48~!#48Omflfkfjfgff!#C5$!#48%`!#48/_f^O3O2S3F!#45:EO3S3G!v]$3G!#45']!xs3fO2S3H!xs'efd!#gj%f!#3\%a!#TL%!#gz'!#{]&!tb&!#453`O2fQ!#45,F!#3u'!#42$^!sR,Q2Jfm!#4/4H!#4/,!#DG%OOfLQ2RfKQ2Tfh!#4/2!|N5c!|N+jfhfe!|N/jfb!|N,af`O3S3I!|N5I!|N2nfk!vY3hO2S3J!vY'b!|N'IO2S3K!|N/b!|N/bQ3KO2fi!|N,K!|N5i!|N7J!|N3J!|N2J!|N;!v%%kfiff!v%/kfc!v%,bfaO3S3L!v%5L!v%2ofl!v%3iO2S3M!v%'c!v%'LO2S3N!v%/c!v%/cQ3NO2fj!v%,N!v%5j!v%7M!v%3M!v%2M!v%8!#3Odf!#3O7bO2S3OO3O9fm!#3O~!#3OOqfpfofnfkfj!#@m$!#3O%d!#3O/cfb!#3O$P!#3O:OO3S3Q!v]$3Q!#3O'a!xq3jO2S3R!xq'ifh!#b1%j!~v&e!#Oe%!#bA'!#s'&!tb&!#3O3dO2fU!#3O,P!#3O1bO!#3O/q!#3O4R!#3O,!#B#%OOfPQ2RfOQ2Tfl!#3O2ifmfkfh!|2/nff!|2,efdO3S3S!|25S!|22rfo!v?3lO2S3T!v?'f!|2'SO2S3U!|2/f!|2/fQ3UO2fm!|2,U!|25m!|27T!|23T!|22T!|29!uq+ofg!uq,ffeO3S3V!uq5V!uq2sfp!uq3mO2S3W!uq'g!uq'VO2S3X!uq/g!uq/gQ3XO2fn!uq,X!uq5n!uq7W!uq3W!uq2W!uq6!~{ej!~{8fO2S3Y!~{$q!~{~!~{Quftfsfrfofn!#?X$!~{&h!~{0gff!~{%Z!~{;YO3S3[!v]$3[!~{+e!xo3nO2S3\!xo'mfl!#\v%n!~J&i!#Lq%!#]-'!#lv&!tb&!~{4hO2fY!~{-Z!~{2fO!~{0u!~{5\!~{-!#@m%OOfTQ2RfSQ2Tfp!~{3!{z$qfi!{z,hfgO3!{w4!sB%ifhO3S3]!|'2vfs!v:3pO2S3^!v:'j!|'']O2S3_!|'/j!|'/jQ3_O2fq!|',_!|'5q!|'7^!|'3^!|'2^!|'7!uX5jfiO3S3`!uX2wft!uX3qO2S3a!uX'k!uX'`O2S3b!uX/k!uX/kQ3bO2fr!uX,b!uX5r!uX7a!uX3a!uX2a!uX4!~[en!~[8jO2S3c!~[$u!~[~!~[Qyfxfwfv!~_$qfpfo!~[&l!~[0kfj!~[%d!~[;cO3S3e!v]$3e!~[+i!xm3rO2S3f!xm'qfp!#Yb%!#wC%fm!#K?%!#Yr'!#gC&!tb&!~[4lO2f]!~[-d!~[2jO!~[0y!~[5f!~[-!#?y%OOfXQ2RfWQ2Tft!~[3!{a1lfkO3!{^2zfw!uo3tO2S3g!uo'n!v|0mfl!v|%!$-w/n!{g/nQ3hO2fu!{g,!$-w5u!{g7g!{g3g!{g2g!{g5!uB/{fx!uB3uO2S3!$-?&fo!uB0nfm!uB%j!uB/o!uB/oQ3jO2fv!uB,j!uB5v!uB7!$'M23!$'M13!$'M2!~%er!~%8nO2S3k!~%$y!~%~!~%Q}f|f{fz!~,$uftfs!~%&p!wg0ofn!wg%l!~%;kO3S3m!v]$3m!~%+m!xt3vO2S3n!xt'uft!#WS%v!}P&q!#Iq%!#Wc'!#cU&!tb&!~%4pO2fa!~%-l!~%2nO!~%0}!~%5n!~%-!#?#%OOf\Q2Rf[Q2Tfx!$'62!vY,z!uU3wO!$&d'q!v_0pfoO3O2!{E/r!{E/r!sT0qfp!w5%oO2fy!{Y,o!{Y5y!{Y6!tZ%xO2S3p!{c3p!{c2p!{c3!tn+s!tn/s!tn0rfq!tn%qO2fz!tn,q!tn5z!tn<yO2S3r!tn3r!tn2r!tn0!}Qev!}Q8rO2S3s!}Q$}!}Q~!}QPp+01Bp+01Ap+01@f~!}^$yfxfw!}Z&t!w[0sfr!w[%tO!}Z:sO3S3u!}Z%u!}Z+q!{'3zO2S3v!{-'yfx!#U^%!{T&fu!#HP%!#Un'!#`z&!tb&!}Z4tO2fe!}Z-tO!}Z1r!}Z0!un$!}]5v!}]-!#>%%OOf`Q2Rf_Q2Tf|!#<`2!{'$u!{'/v!vN0uft!vN%wO2f}!{',w!{'5}!{'<|O2S3!$+m23!$+m13!$+m0!t_,w!t_0vfu!t_%yO2f~!t_,!$-D5~!t_<}O2S3z!t_3z!t_2z!t_-!|bez!|b8vO2S3{O3O9!x@$!|e~!|eTFp+01Ep+01Dp+01C!|o'}f|f{!|k&x!wb0wfv!wb%!$-M:3{O3S3!$-M$3!$-M+u!|k3~O2S3!$-M'}f|!#SN%~!|:&y!#F`%!#S^'!#^>&!tb&!|k4xO2fi!|k-|!|k2v!|k4F!|k5!$-J-!#<k%OOfdQ2RfcQ2Tp+01A!|n3!{$$y!vD0xfwO3O2O2!sW$!{$+!sI/yfxO3O2!{94!#5D$!{<:!su&S40!{?240!{?140!{?/!tL5zfy!tL<C!tL?BO2S41!tL31!tL21!tL+!|ce~!|c8zO2S42!|c'F!|c~!|cT!yr$Ip+01Hp+01G!|m1!#:h,!|o&|!w`0{fz!|o$43!|o:42O3S4!v}$Q44!|o+y!|o2!t?$O2S45!|r&!tK,!#Qk$!sG$!|J&}!#EZ%!#Q~'!#\>&!tn&!|{4|O2fm!|{,!t{%!|{-z!|{4J!|{445!|{-!#<4%OOfhQ2Rfg!|{&E!#:k5!vK-|f{!{,<F!{,?EO2S4!$1I24!$1I14!$1I+p,4LAWSg00dR!$9t3!yx-!y'8O8!$~u$en!sa83envO5S4!%&@%gM!sL>!sI%hh!tO@!sM'jI!sm:4!sF%ke!uAK!%++&mF!sXCO6!sP%nb!u<C10=!sI<!tF+!st%11`!sN&!sH$!sB&3!sB%3B!sB=4e!sB=6G!sB=7j!v5B!xH'6g019L!u>D!sW,7O2!s$9S48!#6&cp+01D!#6,6p+01@O2S49!#60&K!#60~!#60ROp+01Np+01Mp+01Lp!#6?4!#@8$!#60$p+01B!~f/p!#6Q'!#69$!$8`:49O3S4!$8`$4!$8`+~!#695HO2S4<!#69,!tT%!#AP$!sG$!s[%p!#6e$!#KW&!#V;'!sx'!tz&!#6?2!s=$O2fr!#6B,:!#6B0!uF%!#6E2O!#6E4!$8u-!#7c%OOfmQ2Rfl!#6E%J!#6E147Q48f1p+01Qp!wB+!$Y+I!v+$!$Y/3p+01KO2!vP-!x0$Lf^O8g01;0Q10!t4$O2g01<F!{PeH!{P;DO2S4=O3O9S4>!vS$!{S~!{STSp+0!tv%!wA$Pp!{]0Kp!#?$'!{S,F!{S3!#I%$!{S%?!{S;=O3S4!yX%4@OMS4A!#3g1!v;'4AO6!{q%p!#>R+!xG0LO2S4B!xJ-!tu,!#@^,!sP$!{F,GO2!#Ji&!#T^'!{}/F!{}9FO2fv!{}-?!{}5D!{}4S!{}5B!{}-!#@j%OO!#U;+!%084!%0/'!s8/4Q22O1O1S4C!s,%D!%0L'4E!s,%F!s8,GO2S4Hfp!},&N!},,!w]%!%F;~!%F;Np!zF5!#6}+!xJ,!zZ$Op!#740!zD,Ff0O3OO!#ww$!sV+H!#w}'!sU$f1!#x$&!#lh/!sP$f2!#lk$n!y$&J!{N3If3!#M^+QO2!#D-1!sZ$f4!#D1'g01=aS4I!{F$!#<:eN!#KA75O2S4J!#<7&U!#3b~!#3bRYp+01Xp+01Wp+01Vp!#3v9O!#3b+L!vo3Kf5!#3_$K!#3_:JO3S4L!#3_$LOM!#3C-I!#3C5RO2S4!$:1&S4N!tY1!#=y1R!~g,MO2S4!z<$!#WH1!#aC0}!#3[/!%=\/S4P!su,LO2S4Qf|!#3a,K!#3a0f5!#3^3YO1O2S4R!#3a0M!#3a%S4SQ2Q!#55&OOfwQ4Hfv!~\&T!#<c,3i214DLENpB1121i223DLO!s3$2i234DRNG!s4$3i244DATA!s4$4i252HW!s2$5!u{$!#3H~!#3HR!#:c;!#R`+!#C`+!xV-!#:f,Q1X!yk$!#3N0!s\$G!#3N/F!sP-!#3T8G!sH-!#3Z,I!{F3H!sN-!#3`%P!#3`7I!sO/!#3f&?4S4T!#3f3g01@SS4U!#3kC!%JV$Q!#Zc$V!s`%AhS4W!#4MD+01MQ26Q1Ag01C>S4!$ej$7O1S4YQ1oO2Q1^g01C[S4Z!u?$K!u7'Q1oO4!|#,!s0'n010!s#$20000S4[g01D7S4\O8Q4V!ty+!ti'Q27O2f0g01EP!u_E!uQ$FdS4]Q1CQ26f1g01GDf0!ty$O4O7i262x0i271fi281rn2001126000120127128!%RF%4^!#6k$T!#6k~!#6kR!#6f1Up!#6f5p!#9<$!#6k&K!#:\3!yz/S4_O2S4`!x;&!s?&MO6!#6[%H!#6[5QO2S4!$20&S4b!tI1!#MQ,!sS$Q4!tj$!#6I;f|!#6K/K!#6K0c!#6K+KO2S4df{!#6K,!u2$!$9f'oO2S4f!#6J/X!#6J$g!#6J0a!#6J'hQ2Q!#DW&OOfvQ4Hfu!#6J%S!#6J&g01GaS4iQ1G!tk$D!%LV6!s5A!#Ch-!s%2zO1S4j!%L}+S4k!s3/lO1!s$AS4mg01HDS4nQ1GQ4mO2O3S4og01I7g01IcQ4iQ!#Fx$23O1Q4n!s4&!t&$2O3!sF'o!sA-k!sA-3Q1PO1S4p!#F@3DQ!u0/O1S4qQ4nQ4pQ4q!tU%rO4S4sQ1RQ2Dg01JUS4tQ1<Q!s+@g01K!%k&$S4ug01KoS4vQ1<fwO2Q4uO4Q!s5%~O2S4w!s8-p!#_M&x!su'u!s?%Q4f!sa&S4y!sT/PO2S4z!tQ1!sZ+d!t=0p!#cd&{!sO32Q!t'+|O4!sV/HO2S4}!u^7!sb&f|!sa+~!tE'QO2S50!t34M!sP'51!t1/GO2S52!u892G!sZ+3!sX,AO2S54!tW3y!sQ+5O4!u<$2T!wm=!s\'}!s\+6!t/,!u7$7!vm4g!sR&!u4/OO2S58!t&9{!t&+9!sW,BO2S5:!sQ3z!sQ+;!t-,Q4bO2!u3>Q4c!xO4DO2S5!sO5h!u16FO2S5=!t$:e!t$4@O2S5>!u/3x!u/+?!w<%O4fvQ26!{l%LQS5@Q1;Q4fQ4fO3S5A!#PZ6!#4&7DQ!#PM$!}T-5BO1S5!s<+S5!ud$E!sy4DQ!#Po,5!u^$G!#=O15!#5~5O7g01M>S5IQ1=Q1HO1S5J!u^$HQ4oO2S5KO2Q1LQ5Jg01MXS5LQ10Q4HO2Q5KO3dS5MQ5IQ26g01NZS5NO2S5OQ1L!s9%O:S5PQ4oO1Q5N!sU$QQ!t:&Yg01P:S5R!#@u$5SO1S5TQ4vQ5SQ4]Q!s?$Q4sQ1RO4O2S5U!tX&Tg01PfS5V!s~&U!s~$Wg01QWS5X!wM%S3S5Yg01T;S5ZQ2D!{}=!s+$5?Q5>!xl%5=Q4yO4Q!{t,!xm'50!sH&<Q!#3;2IO2S5[!sy1!|l&Q4OO2Q!~_%!#3]&53Q5:Q!{_%!}lE!#6,$S5\!t>,RO2S5]!{%4R!{Z-!#5x'~Q4{Q59!|s/N!|sBP!{q+!#7<4S!t2,!#4r:!#MC,!#P?,!#Gw0!t0'54Q!#4l&O4fwf0!#M/72i291ypB0129!|y%Q!|t'g01UBS5^O3g01UgS5_!s>$Hg01VLS5`Q4p!s7$rO3O3S5aQ!sG'!tu'!vj$bO3S5c!|@-101Q5Hg01W7S5dQ5AQ4GQ5DQ5FQ1RQ4pQ4r!{0$AQ!}I%e!s4'!}2$fO9O4Q5AQ26!|,%f0O2S5g!|#%Q5Af0O3S5h!s3$hQ!#W26!#JEF4V!sP$!#J5HQQ4[Q!#I+$!#GN%X!#GN~!#GNR\p+01[p+01Zp!#WJ&!#GX+!#4e$!{a$!#GN+O!yz3N!#GN/5iO2!#GK3S5j!~mF9Q4{!z^&[Q!#?e0TO2S5k!{_>p!#;j&lO2S5m!sm&2!#3:3LO2S5n!}>954!~R&o!t$3PO2S5pO2S5qQ!#?<0KO2S5r!u8'3Q4xQ56!|f%S5s!#3kA5:!t?&t!sw,UO2S5u!~;9!#Hz$\O1O2S5v!~q+S5w!sf,SO2S5x!t84!#6f$S5yQ5=Q5\!#4F,!#K~4!tQ$z!#K~&5{O2S5|!u89!si1!y5&!#K^,5!#A-&!#7,+!s\4Q5z!#K-&5~!#>~5JO2S60!tH?5i!#51,<Q4~!v4$61!s,%2fz!#4l$f1Q5EQ!#=9363fy!#5T%W!#[]0:1KpB112:f1!#3J'g01XWS64O3g01Y7S65!#;B$YUS66Q5^g01[2S67Q13Q14Q1OO1S68O1S69Q4iQ69!v>'Q4n!s4-O2O3S6:O2S6;O2!uQ$LQ1<f0!#?[,!sM$S6<O3i2;1bpB012;S6=Q!tR$!x7-oQ6!#vG$6=Q5IQ1<Q6<O2S6>!x[2Q4fO2S6?!sU&g01[ZS6@!sg+6g01]>S6Ag01]fS6BQ5^Q5`!u,$;Q6:O3S6CO3S6Dg01^RS6EQ5^Q69!sA$O6S6F!u<%Q6DQ6<Q1<eO3S6GQ!#ZD$5jQ!wb$5E!wF5Q!#PT8D!#CM6~O1S6H!#Bd%6I!#CR0O1S6JQ!#OY$6J!w+%Kg01`1S6LQ6B!#OZ+!wk%M!#OB+!sq$!#O]819!wx'NQ6:O4S6O!#Ny$!~g'!~X45wQ!}L+5y!z|&!w\%P!}F'5|Q!zr%!$N2+!#EA,!#Ef+O2S6Q!zr7Q5IQ!#Dx'6KO2S6R!#Dx&Q!#Ds$5EO2Q6RO3dQ!#D`&Q5PQ6K!#D[&!sj$!#D@3!uV$O4O2S6S!#D@&Q5V!s^%6SO3dg01`]S6T!zH$<Q5YQ!#D1F4~!}g$uO4Q60Q4yO4S6UQ!#5V+!~L'5q!#4n$6VQ4}!#7{3MO2S6W!w61t!#7j2QO2O2S6X!#7g$!#8R'53!#5h+S6YO4S6Z!#DJB!#:D$S6[!tQ,VO2S6\!sJ-!#7]3]!#vK%!#7Z%6]Q!#:o'!#9g&f0O2S6^Q5y!#7F?!t:$_!#7F%O2S6`!tv:!#7C3!%l{/!#60'[!sY;Q6_!#7@%!#EU,r!t5@!#>Y0O!#>Y/6a!tC,!#;n'S6b!{Y${Q6Qfz!{:&X!#E\0<1tpB012!#3O%f0O5Q6FQ!#3P'!#CJ~+01R!#CJ3Y!#CJ~!#CJR]p!#CO4!#d%1!#Q6&!#CJ&PQ6aO2S6c!#aC$6d!#C3/6e!xK&!{p5!zt26P!zj'6`Q6bO4S6f!x:<!#7zB!s;'!#7r+g!#7r4h!#7r&h!#6~$iQ!#7m122O1S6j!#7m,g!#7m%!#7R'k!#7R/!uU0!#4&,6VQ6P!#3q&6WQ6Y!#PC$!uX&!#7G2!#7J$B!t|-2S6l!{87S6m!#7O0iO2S6n!#7O16QO2Q6n!#7O3i!#7OAk!#7O'o!#7O/iO1Q6oO3dQ!#7JR56Q4x!#31%r!#Hf$!#5@+!~c'6X!#7l%^!#7D3NO2S6p!w-1[!#7D2R!#4x$!#H,%!#7s'53Q52!yz&!#TbC!#9@%S6r!tK,WO2S6s!sJ,!#7>4^!#7>/!xn,5t!{E$o!#71?!t,$t!#71'!tf9!#7-4Q!#7-660!sY;Q6t!#7-4n!t5@!#7-0P!#7-+S6uO2S6vO2S6!#gM'!#;H'O4O4f|Q6lf{!zw&Y!#71-!#7+2g01b9S6x!zo$eQ6mg01cQS6yQ!#yY$]Q1JQ!&Ri$Q1n!#;O+!#FM-zg01d8S6{Q11!u'$IQ2JQ1ng01d]S6|!sn%!sa,!#UH$!#<B,!t2'!#H#'!sH%!t1-}O<f!zu$zg01e?S6~!xg&Q1nQ1o!xw/g01edS70!wl&Q!u/%1op!$-c&!sW$1QO2S7!se'!#|L$S!s<$O2!&X+$!s+%g01fUS72Q1yQ1|O2S73!$`B$Q1yO2S74!sh'|O2!s?'}!si'S75!s/'6!sN'!s\$7g01g=S78g01gYS79!t,%f1O3pB0000i2=2Ha!ws$=S7:Q77Q78!si'}!tq-!sF$;f1Q5Ig01h=S7<g01hc!t:'O2Q74eS7=O1S7>Q75!vw$AQ1Xg01iDS7?O1Q1BQ7?O1g01j0S7@!#{K$jNS7AQ1Af2O2S7Bf!sE$lS7C!zE%4S7Dg01kJS7E!s8$g01khS7Fg01lLS7G!s;'m7S7Hg01mVS7IQ7Ig01n6S7Jg01nVS7K!t<%oAS7L!s1&dS7M!tr$5O2S7NQ!s4&!&LU%2S7OO3S7Pg020GS7Qg020nS7RQ1AQ!s<$1QS7S!sY$oO2S7TO3O4g0224S7UO7g022TQ!tn&Q7JO2S7Vg0236f0f2!#\e$Q64O2S7W!#eg&23hf0f2O2Q64O3dg024T!t/%f1O3O4S7Xi2>4__ffpB212>i2?8__varmap!s8$?i2@5__wit!s5$@i2A4__x1!xQ$Ai2B4__x!}T%B!wi'!$RX$^f0f!ul$YQ2?Q7!$#s$O3!xj$!$-F$Bf0!#352V!#C=-!#5=%i2C7__arith!tR$Ci2D6__sat9!s6$Di2E!s6%8!s6$E!s<'F7!s<$10!s7$Fi2G4cstr!s4$Gi2H3HK!sA%H!u&&6cQ6dO3g0253S7!$%e$!#64%6vO2S7[!~_$!#Cz~01T!#Cz3[!#Cz~!#CzR_p+0!v3%!#D++!$8o6Uf0!#Ca+!#>%E\Q5=!#8a%n!#>%%s!#9^26!#NJ$!#AT,!#tG1!#<n&!#=t+SO2!#kU&!#>H'53Q4}!#<N%!#kUD!#?g$S7!#kU,XO2S7]!#;F8!#7x$_!#=q0!#@D'6[Q6PQ5t!#=q?!t,$^!#=qSR!#My7r!sY;Q7^!#=q3!#R%1!#=q@Q!#lP9!#Al+O4f}Q6lf|!#=h%Z!$P?-i2I1zpB012Ig025O!yn6!#gE1!$0%6!#gO,!tb%6u!$4N+!#^,&!ss$!$U`1!$Ef$Q6<Q6!xB$!$/;1!$/3,Q6wp!$/61!$T[$_f:fwfvQ!#?['^!#?[6^!#?[/7_Q!#?V3Q!#?Q$^!sW-!#?Q-^!#?Q76}O<fzO4S7`Q7_Q!#??$_!#??1!zE$S7aQ!#?=$R!#>}%b!#?@+RO2Q!#?51T!#?55S7cQ73Q76Q7:Q7;Q!#=%%XQ!#<v-Q!#<R%Q!#<H'274S7d!#:S+HQ7I!s%$JQ7F!s=9KQ1AQ!#;M%!vT,eg027XS7fQ7eO4Q7UO7!shBeQ7f!sn'sO2S7g!s^&O7Q7VQ7X!#;7$!#;'$!#:z$!$fj&!w$&!tM+!s;0!&d_$7hf!#91$C!#9c$!#9o-!#9d$!#9\$!#9U%7heQ!wn37aQ7bQ!vvWQ!vqXTQ!v\/S7i!v_NNQ2NO1S7jO2!vdLo!x-/k!vb/!sm$2!v_P!sz+4\!wV%4\!sm&e!#hR%6!&vO$!#fs$<f0O3!#ht$Q6>g028?S7!%?Q+1S7mg029!&#f'!wc>2!&ff&:O1S7nO2S7oQ!#Ge'7n!#Ge+xQ1y!s7$S7p!#Gp+q!s/'r!#G3%!#G[$7n!#G[+!#GU&s!#GU/!sk,!#GU&t!yA5f4Q!#GI$uQ7q!yN\!xyDg02;7S7vg02;^S7w!}Z-yO2S7xQ1;O3S7y!y4H7k!vQ$!wA'p!x|/i2J!#C<%1!s7$J!y5@Ji2K!sU&2!s7$K!yL/O2O6S7z!y'+Q7mO3eQ!s80lQ4\O1O3eO^Q2?Q7[Q1oO2f0O6i2L1H!so$LO4OBi2M3sf!tQ%MOB!s-%!x$$:!#qX'Q5NO3g02<AS7{!#}|~!#}|+P!#D\3W!#D\~!#D\R!#=X6!#=N8!#aX'N!#?N2M!#fI/7|O!#}|4!#E6E;!#{:&Q4}!$1h%x!#@{=!tX$!#@c,=!#EH'!#hT05yQ5m!#E6%!#Y<&53!#xZ+!#E6:5o!#cU+!#Dp7[!#Dp0!$1t'5\!#i8+!#Dp;TO2S7}!#DpSN!#Dp72!sY;Q7}!#[c4[!t5?7|!s~,!$3l'O4O4fyQ5Gfx!#DV%V!#{S-Q7Z!#R8$Q26Q26p-0f0Q78g02<`S7~n0112;!#|A&i2N1e!}L$Ng02==S80Q5Nf0O6Q7~Q7{Q7~f0O2S8!#3d$L!#\G%:!sl&1!$2$$f0O!sF%:i2O2b!#4I$OOBQ!$a;lM!$a;6!{9+2S8!%,\'!$QT~!$QT~?Q4`!$`x782O3S83!xx$83!$`x0HQ!$P{e4cQ!$PT&!$PI+!#3Z$!v~'O2Q!$PA$!$P-HO7O3!ym%!#XG$!yL%!#?H$4!s+$!#]6$!uX&!$_4~!$_4Q!#M@1!wm,!#L}+!#7++!#M/-!$]G-TQ1Af1f0O3!$_80!s`$K!$_8/!'3p&2f1!sT$!$_<8K!sL&3!$kr$!$_@-M!#8M2L!sR&4f!sP$O!$_D%TO!$_D6M!sS&5f4!sS%!$_H%2=Yp!zx'!z_%f6f5f3O6Q1LQ1=!x%$?O1S84O1S85g02?7S86!u_&WQ5}!#OB'4Q4vQ84!t8$?!yu$>f6!#:-%!si$7!tt$3g02@<!up%f7f6g02@[!s5%!tT$!tx&7f6O3f3O5O5!sO$O1Q6!yc%^!uS/f8f7O3S88O2S8!$12,!sG$LQ1Af0!sX+f!sK$:!#Bz$8;!#G0%I!s~2f7O2S8<!sq6Q1^!'2N%!#I4$8=Q!sl-!#L6NA!#Ei4A!yb$O2S8>!#En+!#ET?L!s+-NQ7eO3!s'&Q!s<-xO3S8?!#P%'!#ES8!#c;$!u^/Q8=!uw/!un$!vT$@!#c0&!#c&&f>O2!#8d%!#KyH89g02A?S8A!x,+O6!#p,488O3O2S8BQ!sO$!s;-!zY%AQ8B!tw$<!#j6$3!#Vm+_!#Vm6_!#Vm/8C!#Vm;_!sW-!#Vm-_!#Vm<{O4Q8C!xj&`!#Vj1`!s^$6~g02B_S8DQ1Af:O2S8E!sO-Q8E!sM$!#W6$T!#oM1T!#W34V!#W35!z$I!yv,g02C?S8F!#S;[N!#S;&8GQ2SQ7IO1Q8GO8!y~Fp!uD%!{X%H!#O6,Af0!v-$!vF$@O2O1f5O2!yvAi2P5cstr!#?w$P!z,0!vS%8!w8$IeQ8I!yf%f:f9O3!{V'!#3V,!s>$!{Z$!{F&9O2!#D,,3g02Cc!#5U%!&D}$!$:^4DQ!'1b&S8JO1S8K!$%e'8Lg02E=S8Mf>!zp,a!zp7a!zp1N!zp<a!sW-!zp/a!zp=}O4S8OQ8N!zs&b!zs2b!tB%P!zO&U!#^_$8Q!zR,U!zR5W!#^_68R!#ZgV!z;FS!~b$LO2S8S!#56A!xs'L!#YTQ65Q11!zI%!y4%!vc+!s4&o!s/ay!sJE7j!t:d!#P3'!s$HS8TO2S8U!z%$nQ1^Q8LQ2Jf0!#4N$pO2i2Q1n!~%$Qg02F\S8V!sP/!z/$!s%\!|8$S8WO1S8XO1S8Y!|I,Z!s1,[!s1,\!s1,]O1S8^O2S8_!tx$!te,1NQ1cO1S8`O2S8a!sD$S8b!|a$!#4?$nQ1Af!#\a$!%U|$AQ1Ag02GGQ1nf1f0!#;,$0129!sK&8_Q8ag02Ge!sj'!s%/^!sv0!s19^!sS&!}k$g02HK!tE+HnQ1^!tE&4O2i2R1m!s]$R!w@%Q8LQ8L!~M&8LO2Q8^Q8`g02IR!#3+&!s%$2J!wZ$!tO9!#36+!xN%!uP']Q8`!t&'!vP$cO<OBQ7pQ7p!s>&7pO2O<Q!#3K28PQ8QQ8RQ7oQ7rQ7sQ!#`,6Q!#_~I!#A6D8S!~h'!tv$dO3!~{$y!~pC8b!~h0!#_5A!s+$!#_&04!{Z08U!|,+eQ8DQ1?g02J7S8!y2%!#G5%O1S8fQ8TO4O2g02J!#a`$?Q!s;'6!sz1D!sB$MO2S8g!t,,g02K2O8!#K4+\!xz$MO4!$Ar~!$Ar+W!%%M$Q4XQ4Y!#;j%;O2S8h!#;|$!%%E&f;!%%?G!sV%g02LTS8iQ1Mf!#HI$EO1S8jO2O1g02M4S8k!su$!#`_,^!#UW~!#UWRbp+01ap+01`p!#~L&!#wR7!#`_+U!#Fs2T!s1%f<f;O3S8!&%_$8mO2Q8hO2f;!%$',R!#]s5[O2S8!%zC&S8o!tG1!#W/1[!#`]+VO2S8pp!#xY:p!%?72!#^W,U!#^W-S8q!s{,UO2S8rp!%`|$!s['8mO2S8s!#Vy/8l!sb%t!#`t/!#?f%u!%$L/8!%{:&S8vQ2!uG$!#z22O!uS$AQ4!t{$@!#WV%]!$F/+oQ!$}&&!#a36!#bg-tQ5[!#`x%8!#`D28t!#`h+!$%4'ZO2S8w!#`u88r!$>R'W!#d`']!#b^85!sP%S8x!sc'pO2S8y!$RE%!$p^&53Q5rQ6rO!$'4G}!sz&z!t~,!yF$!$}h38u!uQ6YO2S8|!tw4!$,o$S8}Q5nQ7!$ba-8o!#e4@8q!v-+p!sB4!$d6+Q!%$/:8s!sf+0Q6[!#d]&!xk%!$o?-8t!$y5$8~!$a`790!y>8O7Q5MQ5QQ5WQ5XQ!$H$L6[Q6!$u5%!u1,!$+\;f=f<O3S9!|M%9!#gU,!w^,!si'8y!vN,!yV&!#kn0!xI'!}:,WO!$1Z'!#jE+3!wr,!$HMD!{g%S9!%%y,\O2S94!uQ9!}r%cO!#kh/!{y+8xQ6WQ8}O!#kh>!t,$5!#khSV!#47-!#kh'8!sY;Q95!#kh47!t5@!#7Q0UQ9!$1U2!}B,!zF%Bf0!zM&!yr$^!$HD39!zg35^O3Q5aQ!$v?390Q5dQ8~!$v:6eQ!$u|%8~Q26Q!$ur+!s|$92!{e$f0O3!t<$!sA-!zL5?f>!uJ%!sZ,!#wR~!#wR'[!#?85?O2S96!#?81?!#?8MQ!#?3$@Q!#?'$Q!#>~4b!#>~~!#>~Rfp+01ep+01d!|R$p!#?0/!$7f,!#>~+Y!zS3X!x6&@f?O3S97O3O2S98O2Q96O2f?!#x`H8}Q6W!{:&x!{s?97!#4e$9!#9#5^O2S9:!|_>!u7$!|L-7!$Z6'\!~R95r!#4:%;!sm3Z!#5=,!$UA'3Q58Q8z!#5=Hn!t%&<!u7,_O2S9=!uu9!#5=$f!#5=0!s`+]O2S9>!t23!#8d%S9?Q4zQ93!#5[?!tK$@!#5[SY!#5[7!$B-91^Q9@!#5[4!$}$>Q98!s~,6pQ8x!#5F-EQ63p!%o9$Tp!#]+$!#s'+!$vs2!#409>f=!#40,S9AQ64O3!$UU&oO2S9B!#`B&oQ6!{M$CdS9DQ9C!#l5%6?!sD$!$Nf%NQS9E!$uq%!t=5Af!%nA$9F!{0%Gf0O2S9H!tD$!#lE$f1Q1of0O!#6:&!st+!{]$!ta%I!tt%!$LG$9G!tN+Q9E!%MW%S9J!sz/0Q9Fg02Nn!s-%PSQ9F!#aC+g!#XW'!#aC,g!#aC/9K!#aC;g!sW-!#aC-g!#aC;!w{$O4Q9K!#Tv%h!#aC1hO!#hi+[!#hi1[!#a=4]!#hi7!#UeF!#Y3'TQ7?g02QlS9Lg02RXS9M!#P4$SAS9N!s1&j!sR$a!v3+Og02TKS9PQ1AQ8YO2S9QO3Q!sa$Q!s<&XO2!s1&1KO2S9RO3O3g02U4S9SO2!tI%Q9L!s\'Q!s/'N!s+$O!sn'WO2S9T!t+2!w~+S9UQ!t%%O3Q!s~%!#X9$!s7$!#X='@Q1A!s+'Bf3!#XN&O4f!sC+!s8%f3!#s#%3O2!}^$!#Xp&!#l'WN!#s%,!$YA$zO2S9VQ7eO3!#Y/&!#l>'!#m5[9V!srh!tp%6O2S9W!u/,9VQ7x!t|i9WQ7vQ!$<k%xQ13Q1{!wp$!t&2!$=|98G!w5Ev!#]$+O7O8!s$%!#p4@!s+$Bi2S4__x!#3?$!#[u$!s%%!#zy'f!#n\/!}?%f3O2!sI&3Q1^f4!#uy&1qf!'>C0of4O2!s=%!$>n$!}k/!s+2!$\M'!s+$Sf0Q2!%`=3cQ2!#6Q%XQ2Af@fAfBfEO7!#_Q_2O2S9Y!#7%-9F!#6U%Z!#6y$!v3&W!#6v+1!#7q$[!sF&!v&$2f1O3S9\!#nX%9]!s>&1f0O3S9^!sd,2f!}{$_!sd$S9`!#4s%9`!vt'f2O3S9a!s>%g02U`!t@%f1n20!#Ed&12!s-%0!#f7/!tz%9]!vd$R!s+$Q!$`?0fCfB!vc%b!$b0%S9c!#;=%!s9$O3S9dQ!$AA~!$AA-_!#Hm5CO2S9e!#Hm1C!#HmTD!#Hm<f!#Hm~!#HmRjp+01ip+01hp+01gp!#Hw/!#a3,!#Hm+]!|&3\!xL&DfCO3S9!&s%$9gO2Q9eO2fC!#HmH9?Q57!#Ba%!$u\9!#Hm%f!#Ca0!#Ew'bO2S9h!#Cn=p!#FD&i!#Ds'u!#Hm&!#]w2!se'58!#F^%j!sp3^O2S9kO2S9l!#Hs$!#\7'53Q5xQ9<!#HsG4z!t/&m!u@,cO2S9n!u{9!#@I$j!#Hs9aO2S9o!t236p!t2&p!$Ds/!#L}%S9q!#I+?!t\$r!#I+S]!#dr/9!#]o+!%3B91^Q9r!#I/37]!t8?9gO!#J/-9;!#I/-IQ5!$>b%!#I/$e!$DT/!#Em'j!#Em6j!#Em0t!#Em;j!sW-!#Em-j!#Em?GO4Q9t!#Em%k!#Em1k!#Em,^!#Em1^!#Em4`!$/XGp-0!#9D&!#D81T!#D83UO3!#Cl%!#Cj1!#Ch8!#CQ%2Q8>O4f2!s=47B!#Cac9VQ7QQ7T!#AMgV!#DU3OO2S9u!#DUru!sr2g02V@!s]7f4O6!#AqNT4__p!#}J$T!xF-!#>2$!#<5%v!#>Z&Q1^f1!#B%52O2f5!#AFETf0Q7~Q2AQ2If7f@fAO6!#A+,!$,AA!$4P%:!s+$L!s2-!s8+!$X_,9!$X_$Q!#RU9Q9H!sF$!#Qw9I!sc%!#Qd5J!s]/0Q9FQ!#BT-Z!s^%!#BI2[!$Z;&VdS9wQ9\!+Zl'9xQ9wQ9^O!#UL&9_!sR$S9y!#B-&y!sH$a!sY'g02W=!#B#C!$&^&!#B#%x!wE$9!s+$0Q9c!sy$d!$Cu%<Q66Q9iQ!%MY-=!%p-$9zQ1=Q84Q9zQ!$Eg'ff0!#5='!#88%g02W^S9{Q1>Q1;g02XIS9|!s1%Y2S9}Q1>g02YPS9~f0O1O4O3S:0O2S:1Q2Ti2U2bsn101!u<%21112U00!t'+ZPS:!&-E$>fEO2O1S:3O2S:!#V,&;S:5!%O61!#9,$!%O8%!sD%85Q!$Gd4DO2S:6Q87O3S:7O2Q85Q1LQ!up-f0Q!tt$!tn6:4O3i2V1o!tT$V!tQ&:2Q:6O1S:8!vm&9zQ6^Q!t|,Q5IQ9!#nI&:8O2S:9O2Q!v^'Q!vY$Q!vT$Q9~Q:7!vP%g02[b!t%$O6!wU,eQ9s!wV,f=!&E^3Q9iO2!%R:'@!v7-6!%b?%9iQ6CO3S::g02]BS:!s9%!%QH&!u9%g02^bS:<!tE+::!#:2'84Q:!z7%US:=O5S:>Q:9O3e!ut&!s5$Q9zeO3!$&_~!$&_+`!#H^5!xX$?!#H^1D!#H^TE!#H^<g!#H^~!#H^Rkp!#Hc4!#j\1!#Hc$!#H^+^!#H^2]!#H^%EfDO3S:!#Qn$:AO2Q:?O2fDOMO6!#Eh<!s+$9;Q5]!#B5$!%$F:!tC%:@!#C509!%=B39l!#C}+!#H9%!#xR0!#Fw&!#H$+_O2O2S:B!#G}%!#Hh&53Q5kQ!#F'$O4S:C!#iuB!#Jm$S:D!#GF+dO2S:E!uH9!#B\,!uG-!#Jo&9jQ5uQ9p!tJ%F!#GT;!t0$G!%Qi+:H!tl9!#GW4^!#i]5S:I!#L}<^Q:G!#GW0S:J!#KO-!s]8:A!#GZ,!#Km$S:K!#G]+JQ5Gp!&Nx$Tp!#Qf$!%LD?!$I]1!%]R1!$Io&68O1O1S:LO1S:MO1!s$/S:N!s71O1S:O!%Lm%:OO2O3S:Pg02`BS:Qg02`nQ5N!%Lw+1bO1S:R!%Lw+!sv$!s\$S!%ME,L!&-h-:L!#AD%6:O5S:T!$/b/!yq/:FQ!x12:IQ:4Q!w0'!vY1!w`&!$Ll34EO1S:UO1S:V!u\+2S:W!w08O7S:XQ!%MP-:PO2S:YO!%]y1GO2Q:Y!%MP2:P!%MP@!ud$O4O2S:ZO!%MP,!s^$:Z!%=O$aZS:[Q10!tb'!to%!#9r%kQ6CO3!#9A':=Q:3Q!$+|$1Yg02c=S:\Q1@O2S:]Q4]Q!s4$g02cfS:^g02dOS:_!wQ$<Q:Sf0!}~=!}3%<Q5!%NW%!{C,!#4>61U!#4>/S:`Q!~M,!s]':B!|;&a!|j$!#4D$!$+&+!xS%D!#4D2`!~,%b!#4D%!#4s&53!~v/cO4S:d!#4GB!#6Y$S:e!#4G+eO2S:f!uQ9!#4G$l!#4G1!#6h&9mQ6\Q9j!tO%g!#4G;!t0$h!#4G,i!tl9!#4G4_!#4G7j!#8i<^Q:h!#4G2k!#Y[5!x08!#:e&^Q1U!#:Y$l!#4_,!#8O$S:m!}+%O5p+01K!zV&5GQ5bO3!}A%2T!sC%gO4!$I7'!$4\$:XO2S:nf0g02e?Q:nO1O;!#G}+5^Q67Q!%o'/DQ14!#39$1S:oO1S:p!%o;%:p!#3o$qO2S:rO!%o65:pO2S:s!#Ft+t!%o+5:!'/[$:tQ!%o+$:!+>U+1^Q6?!sG'!%nq$!s3$6Q6AQ!%ng1:qO3O3S:uQ!%n_'!s9$!$aQ$<Q:uQ:s!%n\$!#CZ~!#CZ+a!#CZ5EO2S:v!#CZ1E!#CZTF!#CZ<h!#CZ~!#CZRlp!#C_4!$/=6b!#CZ+_Q:lO2Q:vO2fE!#C6,!#3a-:gQ!}y2:!#c&&!#N6'FO2!vk$!}4'!|E%S:w!#:N$KQ!#9w$J!#9w%g!%cGR!#>D8!s%':o!#=g-x!#=z4y!s95z!#>5&z!|f%{!%c|/!%ct-!sd$!%tc8!t:$2O3Q:qO4S:|!$FW;!#8m-:a!v\'sO2S:}!#8g,:c!#fE$!vV,!#=~2DQ!#=n+S:~O2S;0!vx8!%ti1:{O2S;1!#=n1:WO2Q;1!#=n3{!#=nA|!#=n&;2!#=n/{O1Q;2!%d@V9qQ5k!#<g%w!#7]CfGfFO3S;3!#<s0;4Q!#:y+!si':b!#8g$;5!%dx,!$2~1!#;g&!#<s+aO2O2S;6!#<s$!#=J'53!#;J,;7!$50D!%M{%;8!#<p+fO2S;9!uZ9!#<p$m!#<p/S;:!yS-DQ6sQ9!|m$!#<p;!t0$;!#<p+;!tl:!#<p4`!#<p5!~J3GO2O1S;=O!%0N<;;!#j~3!$Gw4!#=%=_Q;3O3O2S;>!#=%,!#A4';?O4S;@!|2%LQ!{h%K!{h&h!%e45:uQ:s!%u:$!&,2$2fZQ;0g02h8S;AQ!&,2%cO1S;!~a$;B!}&'D!#46,!s%A{!}L&;!&F:1!#3|,;DO1S;EQ4nQ;BQ;EO2O3S;FO2Q6MO2S;GO!&,~94!tZ:!s;/!#Lg$;H!tJ;IO2S;J!#>]';K!#>]2;GQ:~!w6$;K!#>]%;J!#>]-;G!#[{%;0!xK%g02hXS;LQ:~Q;G!#[{,;0Q5`Q1G!#`t$j>Q1GQ;BQ69Q;FQ1]Q69Q1oO2O5O3O3S;Mg02jfQ;0Q;F!sl$!#?+$;MQ;J!#?+~!#?+2b!#?+5FO2S;N!#?+1F!#?+TG!#?+<i!#?+~!#?+Rmp!#?14gp!#?15!#?++`Q;>O2Q;NO2fF!#[<9!#7B-;5Q!#;=,>Q;7O4S;OQ2TQ!~4D!#>p3!#>^7!s>';D!{h/!,'F3S;Q!#>E%;Q!}B%Rg02lD!#>D&!&4%,!sc$2O3!z`$S;S!#>%/!u2%!ue0!#7Z0!#5B$;JO2S;T!#7e&;<Q;?O!#U%%L!~L4!#>+$UO1S;U!u%+2S;V!v68!#>-1;RO2S;W!#>-1;0O2Q;W!#>-2;R!#>-@!ud$!#>-$X!#>--!s^$;X!#>-WpQ5u!#>-%{!#8bCfHfGO3S;Y!#>-1ZQ!#<7+!si';6!#<a%[!y{/!$Ly0!#<}&!#>-+b!#;o$\!#>-%!#>]&53!#<]+S;]O4S;^!#>1B!#@U$S;_!#>1+gO2S;`!u]9!#>1$n!#>11a!|<,:eQ6^Q:D!#>1?!t0$b!#>1,c!tl9!#>14a!#>1EH!#>1$d!#>1>b!#>13!#X81!#>1@`Q;Y!#>1$e!tU,!#BJ,f!|7'MQ!{h%L!{h&i!#>-5;MQ;J!#>-/m0Q;=!#RL%!#<O1g02nLS;g!#:z&dO2!#St$2S;h!#qL-!u1+!sR,=!sR-iO2g02niS;j!s|%oSS;k!tE&4S;lg030?!tU'!#;'+lQ;i!#;'~!#;'2c!#;'5GO2S;m!#;'1G!#;'TH!#;'<j!#;'~!#;'Rnp!#;04!$9O+!#;0,!#;'+aQ;eO2Q;mO2fG!#;',!~o5!}s2;T!}s';cQ;fO4S;n!{1B!#Ru<D!s/44!#;@3!#DX1b!#;0$!#S&-;p!#;P4q!s95r!#;c&r!#;c$sg031[Q;k!#S+5!sf$!#S++!#jD-!t<$!sA,!s\0o!sA%O4S;t!#SD;!#86-;!&4V&;hO2!#8,,;]!#NK$!vz,!#Gd4!#<60u!wA8!#<62sO2S;v!#<62VO2Q;v!#<63s!#<6At!#<6'w!#<6/sO1Q;w!#<6WjQ6\!#6'$!$m':!#6g%V!#<&1xQ;!&E{1uQ;!sq%S;y!#S2-!&m?0!#:v&!#<&+c!#5V$z!#<&%!#<Y&53Q7]!{a&S;{!#S2D!#>N$S;|!#<#+hO2S;!&WM9!#<#$o!#<#/!y>-8!}/$e!#;|?!t,$~!$>pSb!#;yEIO2O1S<0!#;y>~!#;y4>!tL@!#;y0aQ1VO3O2S<!uy,!#@=+O4S<2!{r%NQ!{S%M!{S&j!#;y6jQ1;Q;kQ;dQ:sO4Q;h!#</-32GQ;h!vX$3!&Y8$<!~-$<3!~I&!s/$O2O3S<!'^k$!#<U433dS<5!$aC/!#<8'<0O2S<6!#<;&<7O2!sv%2S<8!#<s7!sp+!~g$!sR'9O2Q6Ag034DS<:Q;hQ9{Q<3!sW$4O3S<;O3S<<g0350Q;hQ!t{$!#<y&<<Q<9!#<y~!#<y2d!#<y5HO2S<=!#<y1H!#<yTI!#<y<k!#<y~!#<yRop!#<~4!$OO1!#<~$!#<y+bQ<1O2Q<=O2fH!#P~:!#56,;!&Z|&!ym$!#5,+!#4C&!|6D!#huQ!#ZF1!s2%cO1O1S<>!s,%?!#<\3<@!s95A!#<o%<A!|h%Bg036OS<CQ<:!#<<5!si$!#<W8!t?$!sj$DQ<!~z$E!#<]<!vY88!vYB!#<]2!s%5DQ!'O5&S<FO1S<GO1S<HO1S<!&aY+2S<J!wJ8!#=/1<BO2S<K!#=/2uO2Q<K!#=/2<B!#=/@!v'$O4O2S<L!#=/-!s^$<L!#=/WmQ6s!#=/%>!#7u9w!#=#-<MQ;!'0=1uQ;!$S{%<N!&O,6`O2S<O!x&1|!#=42!%9D$<P!#=4%!#=c&53Q8|!#;f%S<Q!#=4C!#?L%S<R!tN,iO2S<S!uS92Jp+020!#=41!ym+_Q;TQ;8!tL%T!#=7;!t0$U!#R5+<V!tl9!#=:4c!#=:5S<W!#==2J!#==$X!#===<U!$#I1<Y!#VP4!#=@@bQ1!%>K$<Z!#=@+!#AS%S<[!u|%\!|X%OQ!{g%N!{g&k!#=C56AQ<:Q<7Q<;O3Q<8!#=@/7;S<]Q<0!}i%!#<u58XS<^Q1GQ2?!#<l&XO2S<_!#=1/!#=@4<_!#=5%!#<^,!zA$a!wd'b!#=@8!t;'<6!t>'8!sX%O2S<cO2!#gR,39?S<dg039gS<eg03:SS<fQ<0O1Q<fQ<8!$qy$S<gg03;;S<h!u`'!#=\+gQ<c!#=\~!#=\2e!#=\5IO2S<i!#=\1I!#=\TJ!#=\<l!#=\~!#=\Q20p!#=a4!$f26f!#=\+cQ<ZO2Q<iO2fI!#=\9!#5k-<N!#:%&`!#:%+<OQ<QO4S<jQ2TQ!|RD!#=_6D!#=k6!#S_F!s/%:!#=E+!'F<-<!'F<3S<m!s95n!#=x&n!#=4$og03<XQ<e!#SN5!sf$!#Si8<l!#>8<k!#Si'<p!#>2/!vR%!s2&TQ!#6Z1!#6&'<bO2Q!#5J&!#4[$!w+'!#>22DQ!#=`0q!wK8!#=`2oO2S<rO2S<s!#=c/<JO2Q<r!#=c3!';L+<t!#=f9p!#=f'u!#=f/oO1Q<u!sa$v!#=iS:DQ7!$K3%9!'Be2Q2H!#=a,wQ!#;]+!sM'<P!#94%x!#8x/!#M#:!#:@'K!$0%$S<y!#6|4z!#Br,!$jk0!#==&!#>F+e!sY%{!#>F$!#>u'53Q8w!#<x'|O4S<}!#>IB!#@f$S<~!#>I+jO2S=!&d\9!#>I$1!#>I1!~5';|Q;TQ;_!tO$=1!#>I;!t0$2!#>I+=3!tl9!#>I4d!#>I6=!&j7$!s\9Q=2!#>21=5!#XX4!s]29X!sU+!#B9&S=6!|=,PQ!{v%O!{v&l!#=o5!#;O&Q<dQ<eQ<fQ<X!#;@%`!%-;%<b!#>+/=DS=7Q<`Q1_Q!#TA'1y!#TA%!%#]$S=8O2S=9!#>M5Q;A!#=&&zO2S=!%|K$O2S=;!#iq8AQ<a!sJ+<!#St&>aS==Q<`!#St+=8O3S=>O3S=?g03?MS=@Q<`Q=!#=A-=?Q=<!#=A~!#=A2f!#=A/!,~|$!#=7,J!#=7TK!#=7<m!#=7~!#=7R1!#=<5!$Zc6g!#=7+d!{9$!vD$fJ!#=7,!#3#-=1Q!}?2=!#_U0!#D'+yQ=:!}r'AO2Q!|a'!|2%S=B!|5B!#T3W!s>'2NO1S=CO1S=D!#<t3=E!s95F!#=/%=F!|P%GQ<CQ==!#<O5!sd$!#<j8!t:$2O3Q=8O4S=H!#Sy;!#9$-!#8o'=;!#8,/<|!#Nc$!vG,!#<m2!#<p$HO1S=!#<u-=J!#3}9!#<u/=GO2S=!#SW2<qO2Q=!#SW3=G!#SW@!ua$O4O2S=!#SW/!s^$=!#SWW:eQ8|!#<l%!%IN9!#~p-LfKO3S=MO!#il/=NQ=!'?^3<!'2[%=O!#il-!%'#0!#;2&!#<>+f!{0%!#S^&!#<m&53Q8{!#:m'!#S^D!#?8%S=!#S^,kO2S=!#S^?2!#<;0!yR,RQ;TQ;!u9$S=!#S^<!t0$!#S^,=!#S^Ke!#<;7W!~R9!#@Y1L!#@Y%=X!#PxA=X!#@z2O2S=!$++%S=Z!#T\==!#T\2=[!#@}-!s]9!#T\0dQ=MO3O2S=\!sm+!#A[&S=]!vz%^!};%QQ!|l%P!|l&m!#T\8==Q<zQ=>O3Q=;!#=V+Q<]Q=A!~G%!#=03!vd2!ul$!vF0AQ=Y!#<y'_O!#SX&=`!#T4@!su&A!su+=;!sb,a!#T<,!#?k+=A!#?k$=;!#T,%=bQ<h!u1'!#=e+bQ=a!#=e~!#=e2g!#T$5KO2S=c!#=o1K!#=oTL!#=o<n!#=o~!#=oR2!#=t5!$Tx6h!#=o+eQ=\O2Q=cO2fK!#T$9!#6$-=O!#:0&_!#:0,hQ=QO4S=dQ2TQ!{vDQ<oQ!#Q61=!$U{,=TQ!#421!#3Z'=`O2Q!}|'!}5%!t:'!#;G2DQ!#;?0e!}Q:Q!#Px1=!#Px+<tQ!#P%U;8Q8!'qD%!#3q+!#7_1!%^l+O4Q=!#P-3=!#P-$!sZ0!#Hk'!#6#:!#6_1M!#6_&f!#6>6g!#33'!$%q-!$u_0=!#PF3g!sY%i!#;-%!#;]&53Q94!#9`%O4S=j!#;-A!#=R%S=k!#;-+lO2S=l!vM:Jp+023!#;-0!zP+<~Q;TQ<R!tJ%m!#;-;!t0$n!#;-,o!tl9!#;-4f!#;-7p!#PC?n!#9q2q!#TG4!#9q@eQ2X!#9q$r!sm+!#?6&S=s!{b,RQ!{C%Q!{C&n!#P[G=Z!#7n%_!#P[%=`!#P[/@lQ=`!$g{2;CO1S=tQ!$gn$=t!#G6$!+qF$1!#h+4BIS=v!zu1!#9p0!s;2=fQ=!yz$!sw%!#:0$h!s7'S=wO2!tC%2S=x!#:x7!t=+!#30$!sR&y!#QR&BgS=zQ=`!$hL+=uO3S={O3S=|g03CS!ul$9!s>$!#:k+|Q=y!#:k~!#:k2h!#:k5LO2S=}!#:k1L!#:kTM!#:k<o!#:k~!#:kR3!#:p5!$P_6i!#:k+fQ=rO2Q=}O2fL!#:k,!#4@-=mQ!~X2=p!#9T&!yv$!}_&!|pH!#Q>B!#gR7!#QP3!$[+-S=!-^y3S>0!s95!$~U$GQ>!#}a$>2Q6LQ=z!#g65!sd$!#gQ8!t:$2O3Q=uO4S>3!#=%0!vSJx!vS<!#=%2!#QM'GO1S>4O1S>5!uJ+2S>6!#4t9!#QR/>2O2S>7!#QR1=eO2Q>7!#QR2>2!#QR@!ui$O4O2S>8!#QR-!s^$>8!#QRV;_Q8!'oN%!#8=+!#:n1]O!#Q>,>9Q!#;?+!sU'=i!#9,$>:!#>C_N!#>C%>;!#>C5>!&X|%2S>=!#>C+!%#a1!#=:&!#>C+h!sY%>!#>C%!'_P,9>!#<u&>?O4S>@!#>FB!'|t%>A!#>F+mO2S>B!vV:Jp+024!#>F1!#At&=RQ;TQ<!'m4$>C!#>F;!t0$D!#>F+>E!tl9!#>F4g!#>F6>F!#>F>>D!#>F1>G!#VO4!#>F@fQ2\O3O2S>H!sm+!#BN&S>I!}#,SQ!|P%R!|P&o!#Q69zQ=wQ={O3Q=x!#Q6,=7Q=xQ!#g@A!#<T11!#=kE>;Q><O!#=k0>=!s7'!#=<+>JO2!&b7$>KO2S>L!#hC:!#=w%x!sU&O2S>MO2!#Sa%=xQ=>O3S>NQ=@!s4$!#h3->NQ>M!#=_~!#=_2i!#=_5MO2S>O!#=_1M!#=_TN!#=_;20!#=_~!#=_R4!#=d4!$S;7j!#=_+gQ>HO2Q>OO2fMOMO6S>P!|;&!#3\->CQ!}t2>!%@3&!yd$!|{'!|4H!#=bT!s>'=CO1S>Q!#=;4R!s95S!#=N&S!#=N$T!#gr/!#=N/R!#=N;!t:$!#gr'>U!#=N/!v?KL!v?4S>VO4S>W!vE%1!#=T1DQ!#=D0X!#3r9!#=D0TO2S>!%=Z2>6O2Q>!%=Z3>T!#=DAU!#=D'!%=Z/!s^$>Z!#=DW|Q9!++F$!#7;,!#75&2c!#=<,[Q!#:5+!sM'>!+&V%>\!#=<_O!#=<&]!#=<6^!#5<'!#Yh,!%$&1!#<0&!#=<+i!sY%`!#=<$!#=k'53Q9:!#;k'a!#haC!#@Y%S>b!#=9+nO2S>c!vK3!#=9-5!#=91!#@m&=kQ;TQ=!#>b%d!#=9;!t0$e!#=9,f!tl9!#=94h!#=97g!#=9?e!#=92hO!%O;6!#=9=gQ2_!#=9$!+-%,!#AD%S>j!#4'+TQ!|E%S!|E%20!#gI;>J!#gI$>Lf0O5!#:K%>PQ!}T'!}5:!#uoQ!s%2D!#5E3!s%$!%L&-S>!$4H->!$4H4>!$4H4>!$4H&>!$4H$>o!%57;>!$4F0!$v4->!$4F,!#W4$>kO1S>!%?|&>!%?|$>qO4S>r!#v];!#H=-!#H+18LO2S>sO2S>t!#G5,>?!|5%>V!#98&!#5q2!#5t$4O1S>u!un+2S>v!#5yGoO2S>w!#5y2XO2Q>w!#5y3o!#5yAr!#5y'x!#5y/oO1Q>x!#5yJ!#5D->\!#ua,:fQ!#3<0>dQ!}T2>g!#5c>!#DiP]Q>^O!#Di1!#oD'!#Di'!#Df'!s'$zO2Q!}y'!}2%S>{!}5+v!}5F6BQ;J!#[i+>!%E7$>|Q>sg03E2!u\$|!#4f1!%-^%a!|K-!y3'!%U^$!{w/!,GK$!sg+;IQ!s9&6EQ;J!{4$qO3Q6@!sA+6!#`%,EPQ>s!#=W$!#Hx3!&gX$>!#9$%~!%0q'?0!%0q28L!vp'LO2S?1!sX$?2Q!sP8>K!sE%3Q?0!#H^%?3O2Q?2Q;LQ>K!|J$!%fP4>sO2Q!t%%Q6@Q8L!s3%!%I=&!u<%3S?4g03Fl!uL'!#H}'?4Q?3!#H}~!#H}2j!$220d!#Hs1N!#HsTOQ8jO2S?5!#Hv71!#Hv~!#HvR5!#H{4!$_87k!#Hv+hQ>iO2!vG$fN!#sD9!#3R1!#6Y,!#3R$S?6Q2TQ!}ZD!#:y<!#;,1!#:y0!$^]5?7!s958!#:A%?8O2O3S?9g03HJ!#:C+!#HM-!sf$2O3Q<D!sD3!$i-%?:O4S?;!#9{/!u]%!#64C>~!#4n3!v7'!#9m2DQ!#9e/?<!#529!#9e/?9O2S?=!#9e2vO2Q?=!#9e2?9!#9e@!uY$O4O2S?>!#9e-!s^$?>!#H`V<RQ9!+[=%!&2,:!$1R-PfOO3S??O!#CG+O4Q>!%-11uQ>`!sz%!z=,!%1e1!#F`&!t2%!~k$!#5I$@!#Gi%!wv'53Q9=!#FC%O4S?A!#GiA!#J~%S?B!#Gi+oO2S?C!uT9!#Gi$6!#Gi0!|P,AQ;TQ=k!tJ%D!#Gi;!t0$E!#Gi+?F!tl9!#Gi4i!#Gi6?G!#Gi>?E!#Gi1?H!#b$4!#Gi@hQ??O3O2S?I!sm+!#Kq&S?J!{m,UQ!{N%T!{N&1!#=Z;>sQ>zO3Q>~!#]|'AfOQ1A!&Aa~!&Aa+k!#[A5OO2S?K!#9L1O!#9LTP!#9L%L!#9L72!#9L~!#9LR6!#9Q5!$[$6l!#9L+iQ?IO2Q?KO2S?MfO!&AC0!}#/?DQ!{?2?G!z[38L!#EZ^f0!#Tz@f0!#Tb5?NO!#F30!sT&AQ?N!#T|%O!#FC0S?!|N$!sC-Q!|R'!{cK!&1c%g03I!z6$?O!s7$!&0&$Mf0!yI&P!s<&!+-?+3J!/\?%Q9EQ?OQ?P!%gb'8e!&=X%2Jg03K5Q1K!'6j9!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%T8]!#D02!s$~!s$~!s$~!s$~!s$~1O2O4O3!+<9$fOfGO5Q1LQ1A!#8CPO!#8CAO!#8C6QO!#8C:Q!#8C8Q?5O3!#?~$Q?L!#@#~!#@#/l!#@#5PO2S?R!#@#1P!#@#TQ!#9\%S!#@#73!#@#~!#@#R7!#@+5!$]p6m!#@#+j!#F42iQ2g!#F4$TO2Q?RO2S?UfP!&Z\H<~Q9!'v,%!&6];hO!#I{,!#JP+!sR'?@!#LD3!%B#0!#K;&!sv%p!$T]$O2S?V!#LD$!#Ls'53Q<O!#Jv%!#m+C!#N_%S?W!#LA'20O2S?X!u=:J!w7$!#LA1!#Nb&>bQ;TQ>A!s<$!#L>9!t,%Y!%AUSj!#L;5!#DOCf0O!#Bj0S?Z!t3;Q?Y!%Ap3!%rW4!sZ/?T!tX,!#PW,!#Cg$V!#Cg%U!#Cg%2!#Cg4!#37%1^Q?K!tr$!s4$LQ1A!zg-f0!zN&!zx=!#SF$!+>_-3!ub%[!t8,!&[6%26Q1!&[6326!&[6/?\!&[6:26!sW-!&[6,!#RB$!t$'!sq'!&[6'SO4Q?\!&[6$27!&[60!yb%!&[6%j!&[61j!&[64l!&[6C0fUQ8j!sm'!/d2$!'[/$jO2S?]!su+fW!s9&^!su1f2!+2D$?_!+Rg-!'QJ1D!'QEI!+P~$!&Ye$N!s/'O!&u<$3Q7O!'k`$!'kRI!s+$!+O_0!y?$!&s9$1!{N&f1O2Q!'kY+!+Oc0fWO2S?`p+021O!'do-F!&Wq9J!&Ww-Q?IfG!#fS%AQ?M!#Vg+!#UZ2!#Zr%!zR3!#;l+[Q!#;l~!#;l-m!#;l5!-kH$!#;i-Q!#;iTR!yV&a!#;i74!#;i~!#;iR8p!#;n4!$[j6nf0fQ!#;;H=RQ9!+PR%!&=Q;l!#6K-!#9J+!sR'?V!#;;3!%@;0?W!#;;2!'O~$?!&?n%!#;j'53Q9o!#9p%!#;;D!,0]%?c!#;;+1O2S?d!u=:J!va$!#;;0!#=Y'?BQ;TQ>b!#;;?!t,$e!#;;Sk!#;;VQ?!+v~$!#W$,!t1:Q?e!#;93!%ob4!sZ0!~F1jQ2kO!'Fo/!#?a,!#;N$W!#;N%V!#;N%3!#X77KQfQQ8j!#:F+7!#:F67!#:F0f!#:F;7!sW-!#:F-7!#:F?TO4Q?f!#:F%8!#:F18!#:F,k!#:F1k!#:F4m!#:FEV!#:F-VO2Q!#:;-X!#3c%g!sj2!#:4%!'p9bv!'dO&!t3$h!'p9Cq!#<0&!'dO/!#9'GO3!+Jo+?SO2Q1qQ?S!$@A$2!x`,8!x`78!x`1i!x`<8!sW-!x`/8!x`@UO4Q?i!x`&9!x`29!x`-l!x`2l!x`5n!x`FW!x`/W!x`2Y!wS&j!x`9!'}J>!&q_;!'4K^!y++!&q{-3L8S?k!&rtUN!&tr0!sj^e!sjfx!sjf!+Y+'!0;G'?l!+T`'!shNRO2S?m!'8W+!s$%!+%eFWQ1pQ1q!#g8%O2g03L\S?nQ9vQ?n!#C+$!&uU,3!s;0y!s61?l!'5h'1Q1R!#7|&!zJ-!+1U%MfZ!zg&of8!#DqT!s+$L!tH+Q?SQ1o!tY-!s7$!u#4!s<$y!s72!u%,!sE$!u&-!sM-a!t,3a!t,8a!t,3a!t,0a!t,-!#F4~!#F4+n!$-?0s!#F,1R!#F,T!#6q$S?p!#F,75!#F,~!#F,R!t`$!#F21!$g+6o!#A^%l!#@#2!/#;&S!#KG2fR!#F\IkQ<O!#@a$!&G=42r!#D6,d!#Af2?b!#FT2!%I-1!#EN&!#FT+!-mB$!#FQ$!,\u,9h!#E-%!#FQD!'k;%?q!#FQ+2O2S?!+nO9!#;$,!#Ho5?WQ;TQ?B!#FQ?!t,$s!#FQSl!#FQXpO!#FQJs!#FQ4`!te@!yP32n!#FQ0!#Jw,!#FQ$X!#FQ%W!#FQ%4!#FQ-f0!#3:&p!#4$$!#['%oQ!#RN~!#RN,20!#RN5!#]@$!#3G-T!#3GGS?t!#3J'f0!#3?+S?u!#3B,7!#3B~!#3BR!z[$:!#3L0!$:o521!zO&n!xp3m!#3B%U!#3B3TOMS?v!#3EF>bQ9h!#3E%!&#P:v!zb/!}l+3O2S?!&gP>!u&$!z\,!#3l+!%+l2!sb'!#4v%S?x!sm3oO!}{$!'y:%=!+_8,:EQ?W!{X%S?z!#4'Bo!t/&{!u=,4O2S?!&nk9!#4'$;!#4'1!#4X&?qQ;TQ?c!tJ%}!#4-;!t0$!&&E+S@!&pU7!#416n!#415S@1Q!#gB>!&&41S@2!#7~4!#3_@mQ2t!#3_1nQ?BO4S@3!#3b+Z!#3b%Y!#3b%6!#S57M6S@4!'-U$25!+1_$Q1oQ8YfH!#Mg+:!#Mg6:!#Mg/@5!#Mg;:!sW-!#Mg-:!#Mg?WO4S@6Q@5!#Mj%;!#Mj1!xc$S@7!#Mm%!#MJ$S@8!#Mp+n!#Mp320!+D06@9!#Ms2!#MV%@:!#Mv%Y!#Mv1[!#GL%!sm1;!#SXjf!#LL,!+D`@!+oZ$!#G_RQ8VQ1IQ8YQ8]!#PR%R!+:>$@<!x48Q8YQ1R!x'&1RO2!+<p%8cO<Q!wk3@7Q@8Q!vs2@:Q!v>i?mQ7fQ8d!v>C@<!#V]U4Q1Ig03NRS@=Q8iQ1oO1Q8YO2Q8gO2dO9Q1LQ85!'96'25g03NiS@>!#?R%1oO2S@?!s\%4Q4vQ84g03P:S@@Q1?Q8Yg03PYS@!+<E$!t0'MO3O3S@BO2S@C!#>#%<Q66!#@V26?!$f6&@DO2S@E!%5b0o!$]L%!,<_$S@FO2S@!&_Z,YQ9zQ1<O2S@HQ4]!s4%!'@3427f0!u6+1!%7N,!'<I+GQ!'?r,@IO2S@J!'=|8@EO4!t:,!sw@Q@B!sx'KO2S@LQ>sO4S@M!$Vo'@N!$VE2@DQ@!/d;$@NQ7Z!wc0!v]'@?O2!uF%!'@,$85f0!uc-Q>s!sD$S@O!t7&VQ5I!sp2!sJ+PO2Q@C!'Fn&85Q@CQ@P!'Fn$!s4%!t3%!w$7f0Q!vE:S@Q!uc$Q!uc+!tR$@HQ@MO2Q@Of0!'Id%L!#:^1Q@EO2!uz'6@!v/+!&c0&@E!$\c+@FO3S@RO3S@SQ:!sB$69!s<$!uD%!u&/!'@:&26Q@SQ8YQ84Q@I!ti$US@TO5!xH$S@U!u%$e!se&!s5$Q@H!$YS~!$YS-21!#Ex5UO!#Ex2U!#RARo!#Ev,@V!#Ev,8!#Ev~!#EvR<p!#E{4!$GA6!#~/&o!#?/2n!#Ev%V!#Ev3UOMO6S@W!#C3<!#B@$BQ9!+$k$Q!&07;y!#Bz/!';Y3?y!#ET3!%4$0!#D:&!#EC'20!#5Y$!,jv%!#F''53Q:f!#Cu%O4S@Y!#ECB!#G}$S@Z!#EC+5O2S@!,hl9!#?^$<!#EC/S@\Q!#H2'?xQ;TQ?!'`T?!t0%]!#EC,^!tl9!#EC4o!#EC7!&Ku&@EO2S@!&_k91^Q@]!#EN2a!#Hx-!s]9!yE32w!#EN0!#IS%S@b!#EN+[!#EN%Z!#EN%7!$_SA!s%2!sA'!&?0$!s$%S@c!$=&2S@d!$_D%@d!#;4$eQ:Qg03Q7Q64!$rI5!si$!sO$fQ?:Q@FO5S@g!$_4/!yH5!xL2@L!xL'!w|2@_Q>tQ!vp'!v+1!vi&!&>w4DQ<F!uM22S@h!vZ8O7S@i!$_Z/@eO2S@jO!$_Z0?<O2Q@jO3dS@k!$_]/@e!&#}'@l!$_`8!v,$O4O2S@mO!$_`,!sa$@m!sa$nQ!'?t227!#8p%@TQ@KQ!$_|$!'?T,Q:^Q!'?J'@f!'?JC?WQ:E!yu%!%}H430!#3R+@!,-13@X!#3R2!%&>1!~I'!#3R+!|[$S@o!#3R%!#4%&53Q;9!x[&O4S@p!#3RB!+7I%@!#^t,6O2S@!#^t?=!#3R1s!#5v+?{Q;TQ?x!s?%t!#3U;!t3$u!#3U,v!to9!#3U320!#3U7wQ!#3J>u!#3J2x!%[r7!#3J=oQ2{!#3J1!#7Z$S@!,PK&5p+01\!#@N%?<Q5bO3S@z!|\%!'?4%28!'?43@iO2g03QcS@{!#@S2!za,O5S@|Q@LQ@EQ>sf0O7!$gt;!xc5!wg2@L!wg&Q!w<2@wQ6^Q!v;'!uO'!uM%!~?%[!~?&8!$bH5!th$g03SBS@}!u@&!u&2O5O;Q!,i{$@WQ@ig03TaS@~p!#>T9!$1'6!#][2p!$151VfUQ@Vp!%R;6>sQ>sQ@Kp!'Xd:p!+DL:p!+\`-2=fTp!,-j'g03VESA0Q1LQ7<g03V`SA1g03WFSA2O3SA3Q7~!'e]$SA4QA4QA3Q7ZQ7<QA1Q7<Q7<!,8s%~Q78Q7~i2W1cn0112W0003!#Cq$i2X2e!'_V$XQ80QA2!,8t&!,8j&i2Y2HH!sH$YSA5QA5O4SA6!$#a+@V!#S<$@V!,KR%dg03WlSA7Q12f0O1Q12f1O1!/7u&2f2O1!++4$!#fP%1_f3f2O2!s/%!#:6$A8!#}<%!sI+!$<-$!s/$0O2!sc&2f3O1!+,A$!#Vw%A9QA8!sB&4O1!++k$!sB%g03XJf2!tJ%f0!'ii6i2Z2b!z9%Zi2[2b!'o7$[!s+$QSA:Q!uM4A!'j'$Z!s+$[!+,8$SA;f0Q1;Q@KQ7lQ@VO1SA<Q6}!uE+!sC%O!$R$&A<O2O3dO4!w;%O[O4!,H+&i2\2HR!s2$\Q1MfT!#Z,$A=!,Hm$]2H!+n%$]!tc$!#vg+p!#w67p!#w62p!#w6/p!#w6-!sK+A=!sr7A=!sr2A=!sr/A=!sr+!#kf~!#kf-!#js,Q1M!$EF%SA>!#w?77Q!#hA0!#ee-?}Q!#c}1@!&:J3!#p[4A!'9v$!#p[,!#cT&!#bhK!#oL'A>!w9-!#oQ%!#aJ%!#oV~!#oV-2!#P\/!0V%$!#PU,V!#oOHA?Q!#o:/9!#PB~!#PBR=p!#8q4!#8g7!#>d+!#=W2!#PB$W!#PB3VOMSA@!yw/!#<0-@t!#;l5?Z!#;l9!yG%!#;l6!$PV&!#i+'7!#i+&RQ8YfJ!#i++<!#i+6<!#i+/AA!#i+;<!sW-!#i+-<!#i+?YO4SABQAA!#d?%=!#i+1=!tE%C!#i+$!#h^%SAD!#i+'20!#i+42!#i+6AE!#i+2!#hd$SAF!#i+%[!#i+1]!#i+6AG!#i+l!$3A'!#i+BR!#i+^Z!#i+'4Y!#i+$AH!#i+9ZQ4Y!x'&4Y!#i+0!wk3ACQADQ!vs2AFQ!v>jS!tR'SAI!#i7HAH!#i7YQ!#i2%RO1SAJ!#i5?7Q!#i0+RO2SAK!#i0/Q!#i'&Q!#h~$AJ!#hy&ALO2SAM!#hy=!#8t$6<!#8l'SANO2SAOQ!#h`,!#hU@9!#hU&!#h&:AO!#h&LAL!#h&%APO2SA!&&z6!,:d+O2SARO4SAS!#hI'AT!#hI2AN!#eM&AT!#hI2!1F#%QAK!#hI>9QAR!#g}$AU!#hI:8!sJ,VO2QAM!#hI,AMQAV!#hI'AM!#hI5@QQARO4Q!u@+!#g~&ASO2QAU!#g~<AO!#g~/!ud'!#g~&AOQ@RO3SAWQ:!s4$!#gpD8QAW!#NC&!x&$SAX!tg$!#gd&!s5$!#gd~!#gd23!#>-/?`!#>-1W!#g]R!sO&!#gb+AY!#>F,:!#>F~!#>FR>p!#>K4!#P47!#>F%1!#>F120!#>F%X!#>F3WOMO6SAZ!#Ul0!s+4?cQ:f!#[-%!#gb9!tA-fXfWO3SA[O!#V9+O4Q@!-OB3@o!#[J3!%<g0!#ZA&!#[J+!#Y0$A!'F[%!#[y'53Q;`!#U8%O4SA]!#[JA!#]L%SA^!#[J+7O2SA_!uT9!#>P$>!#[J0A`!#]n+@ZQ;TQ?{O!#gv>!t0$a!#[G+Ab!tl9!#[G41!#[G6A!$>P&AOO2SA!$\v91^QAa!#[R1Ae!#l&4!#[R?20QA[!#[R0!#_Z%SAf!#D;+]!#D;%\!#D;%9!#gv'@eQ!#f@1!wj5!vn2AQ!vn'!vF2!un,RO2Q!uB'!tV1!#ZY$!tV4O7SAgQ@kQ@lQ!#dN69!#5N'QAPQ!#dNdqQ;9!|F&!&9S934!|2/!z>,!sR'A\!|23!$xU1!{%'!|2,!wm$SAh!|2&!|a'53Q;}!vq&O4SAi!|2C!~P%SAj!|2,8O2SA!,oz>2?!|22l!~V,@qQ;TQ@Z!s?%!&;p;!t3%!&;p,A!&;pJ22!|58pQ!|&?!&;p2Aq!#hZ4!|&A1Q32!|&2!#4:$SA!,'L&5p+01^Q!#dH$]!#dH':!#dH3AgO2Q!#dC4!zV,O5SAsQAQQAOQAR!#dC?!xP5!wT2AQ!wT&Q!w%2ApQ6^Q!v$'!u<'!u:&h!u:'!u8$!#dC5!th$Q!#d>'!t}2!#d>,AZQAgQ!#d9$!#;'6!#dCUfXfWQAYp!%Vu6ARQ>sQAPp!'a=:p!#dCG2?fVp!,pv'Q!#d4,XnSAtQ!#d/$u!#d/,vQA4QAu!#d/&t!#d//8Q7~Q!,uz%!#d&,!#c|>!#cv&w!#cv%x!#cv+AY!#N-$AY!#cv&QA:Q!#a#&APQ7lQAYO1SAyQ!+{F+!#DU$P!#a#+y!#a#;!s+$\Q1M!$hW%SAz!#Eo$!#`s4A>!#_i2>!#_i/>!#_i+!sI,z!sZ3z!sZ0z!sZ&!#\S~!#\S-A?!#Db+?^!#`979Q!#Y@Q!#401!$Qn5!0po%!#`9,!#YpR!$P_+^!vo%!#`4%yQ!#`/~!#`/-4!$1e5!&tE$!#I--X!#`6I{!#`60;!#Hn~!#HnR?p!#4n4!#4d7!#:D+!#972!#G^$Y!#Hn3XOMSA|!yt/!#7{-Am!#7_5?Z!#7_9!yD%!#7_6!#`639!#`6%4YQ8YfL!#`6+>!#`66>!#`60}!#`6;>!sW-!#`6->!#`6?[O4SA~QA}!#[I%?!#`61?!tE$B0!#`6%!#_h$SB1!#`6+2!#`644!#`66B2!#`62!#_n$SB!+`P&]!#`61_!#`66B4!#`6lAI!#`6H4Y!#`6^[!#`6'6M!#`6$B!$OJ8Q8[Q6M!x'&6M!#`61!wk2B0QB1Q!vs2B3Q!v>jS!tR'SB6!#`6HB5!#`6`4YO1SB7!#`6?9!#`6+4YO2SB8!#`6?B7!#`6&B9O2SB:!#`6C!s;&y!#8q,SB;O2SB<!#`>L;!#`>BB<!#`>LB9!#`>%B=O2SB!/1~'!&$n08JO1SB!%p\+2SB@O4SBA!#`F'BB!#`F2B;!#]m&BB!#`F2:!sM&B8!#`F>;QB@!#_z$BC!#`F::!sJ,DO2QB:!#`F,B:QBD!#`F'B:!#`F8B@O4Q!u@+!#`F&BAO2QBC!#`F<B<!#`F/!ud'!#`F&B<!#`F$BEQ:!s4$!#`FD:QBE!#`F'B<O4SBF!tg$!#`F&!s5$!#`F~!#`F25!#>E5Y!#>E3Y!#`MRy!#`H,BG!#>X,<!#>X~!#>XR@p!#>]4!#LC7!#>X%3!#>X22!#>X%Z!#>X3YOMO6SB!+^$7!s+-?!'XO$u!#R2/!#W$17O!#W$-!,HD3Ah!#W$3!%<B0A!,'-2!0@J$SBI!#W$$!#WW'53Q<S!#Q%%O4SBJ!#W$A!#Y2%SBK!#W$+9O2SBL!u@9!#>N$@!#W$0BM!#YL+A^Q;TQ@!$I+@!t0$N!#V}+BO!tl9!#V}43!#V}6BP!sP&B<O2SBQ!sg;QBN!#W01BRO!%z%6!#W0=2Q35!#W01!#[8$SBS!#D9+_!#D9%^!#D9%;!#`4=!wj5!vn2B>!vn'!vF2!un,@O2Q!uB'!tV1!#VJ$!tV4O7SBT!#`4=;!#5<'QB=Q!#`4d{Q;!,hb$Q!&E-43=!|&,!z6,!sJ'BI!|&4!$}p0!zy'!|&,5!yk%U!|&&!|Y'53Q=0!vi&O4SBV!|&C!~4%SB!%Y:,:O2SB!%Y:?A!|&2Y!~N,AjQ;TQA^!s?%Z!|,<!t3$[!|,-!,Xs9!|,54!|,8]Q!{z?[!{z3^!%]_7!{z>3Q39!{z1!#42%SB_O!#`+,`!#`+%_!#`+'<!#`+3BT!#`+7!zN,O5SB`QB>QB<QB@!#`+?!xP5!wT2B>!wT&Q!w%2B]Q6^Q!v$'!u<'!u:&h!u:'!u8$!#`+5!th$!#`++!t}2!#`+,BHQBT!#`+%!#:g6!#`6UfZfYQBGp+!%dT5B@Q>sQB=p!'pC:p!#`6G2AfXp!,yd'Q!$CR-BG!#LR$BG!#^Z6B=Q7lQBGO1SBa!$of&yO2!#^b/B=!#^b'Ba!#^bB?g!#^X:?^!$?~/^!#]k&!sG,g!sG0g!sG$!#ZV~!#ZV-A{!#^2,j!#^27;Q!#W<Q!~62!#^25!%Hg$!#^2,!#WlS!#^2+j!v\%!%[;%lQ!#^2~!#^2-6!$?;0>!#Fd1Z!#FdH!#^$/=!#FN~!#FNRAp!~j5!~`8!#8@+!#732!#FN$[!#FN3Z!%;h0!#5t-BZ!#5X5?Z!#5X9!y7%!#5X6!#]}%SBb!#^$+;!#^$%6MQ8YfN!#^$+@!#^$6@!#^$/Bc!#^$;@!sW-!#^$-@!#^$?]O4SBdQBc!#Y;%A!#^$1!-am$Be!#^$%!#]Z$SBf!#^$+4!#^$46!#^$7g!#^$2!#]`$SBh!#^$%_!#^$1a!#^$7i!#^$lB6!#^$H6M!#^$^\!#^$'21!#^$%j!#^$9\Q2!x'+1!#^$0!wk3BeQBfQ!vs2BhQ!v>jS!tR'SBk!#^$Ij!#^$`6MO1SBl!#^$?;!#^$+!#_l$m!#^$@l!#^$'nO2SBo!#^$I?l!#8g,SBpO2SBq!#^$L=!#^$ASBrQBq!#^'Mn!#^'&sO2SB!1Fg'!$?C,!#]{0uO4SBv!#]{+w!#]{3p!#]{'w!#]{2!sM'Bm!#]{>=QBu!#]W%x!#]{:<!sJ,yO2QBo!#]{-oQBy!#]{+o!#]{9uO4Q!u@+!#]{'vO2QBx!#]{=q!#]{0p!#]{1q!#]{%zQ:!s4$!#]{D<QBz!#]{+qO4SB{!tg$!#]{'{QBv!#]{~!#]{27!#]{5!1Rp$!#>=-[!#uBHB|!#B],l!#]~-}!#>V,>!#>V~!#>VRBp!#>[4!#J=7!#>V%5!#>V2!,JJ$Af\!#>V3[OMSB~O6SC!#TuB@ZQ<S!#OH$!&R::!$?K-\f[O3SC!#QC-O4QB!%s53BU!#U93!$?o0B!%s5226O2O2SC!%Sb%!#Uh'53Q=S!#O:%O4SC3!#U9B!-@w%C!%Hw,;O2SC5!uT9!#>c$B!#U90C6!#W]+BKQ;TQA!&hc$C7!#U9;!t3$8!#U9+C9!to9!#U945!#U96C!&oM&BqO2SC;!sg;QC8!#UD1C<O!%wh6!#UD=4QC1!#UD0!#YL%SC=!#DT+a!#DT%`!#DT%=!#^@=!wm5!vq2Bt!vq&Q!vF2!un,uO2Q!uB'!tV1!#T^$!tV4O7SC>!#^@==!#5Y'QBsQ!#^@c@qQ=!-Cq%!&6B:3A!|5/!zA,!sR'C2!|54!%P^0C4!|53!#hF$!|2%!0,{,=l!vn&O4SC?!|2B!~P'!|/+<O!%ZD9!|+%C!|+2@!~P,BWQ;TQBK!s?%A!|+<<O2SCB!|+-C!ti9!|+56!|+8DQ!{y?B!{y3EO!%a56!{y>5Q3?!{y2!#44$SCFO!#^?,b!#^?%a!#^?'>!#^?3C>!#^?7!zM,O5SCGQBtQBqQBu!#^??!xJ5!wT2Bt!wT&Q!w%2CDQ6^Q!v$'CFO4SCH!|b'b!|b&a!|b&>!#^B6qQBu!#^B+!u$2!#^B,C0QC>!#^B%!#;'6!#^LUf\f[QB}p!$|{5QBuQ>sQB!&`N$p+!+9-9p!#^LB2CfZp!$|q'QA0QA4QAvQA5QAwO4!#^P,}!#^P%}!#^P7sQ7lQB}O1SCI!#Lx%7j!#^P2s!#^P'CI!#^PCo!#^P1!#ZN'1R!$9Z+RQ!#TP621!#TP$!#N:~!#N:5!#QR$k!#QRH21!#QR^]!#QR'8`!#QR$CJ!#QR9!#QA%!#QJ~!#QJ@8d!#Q?HCJ!#Q?`21O1SCK!#Q?J21O2SCL!#Q??CK!#Q?&CMO2SCN!#Q?C5b!#Q7+COO2SCP!#Q7:BrQCP!#P\LCM!#P\%CQO2SC!'Vr:!s%4!,4I:O2SCSO4SCT!#Q#'CU!#Q#2CO!#NN&CU!#Q#:CL!#Q#@CS!#P[$CV!#Q#<!sJ+WO2QCN!#Q#,CNQCW!#Q#'CN!#Q#8CSO4Q!u@+!#Q#&CTO2QCV!#Q#<CP!#Q#/!ud'!#Q#&CP!#Q#$CXQ:!s4$!#Q#FCX!#Q#'CPO4SCY!tg$!#Q#&!s5$!#Q#~!#Q#4!#P4'AJ!#P/'CZ!#P//!#MM$!$^P&!#FF-C7!#F&;CPO2SC\!#F,9!#G]mCR!#G]BCS!#G]V]!#G]?!x7'QCQQ!#G]K!#@8-CA!#?t5C\!#?t/!#B2Q]!#B29!z3,SC^QCRQCPQCS!#B2`CR!#B2,!#AkP!tL$!#Ak,!ta1!#Ak-[QC]!#AkuCZp!#Ak6CSQ>sQCQp!#Akp!$Xc,CZ!#=,$CZ!#A]6CQQ7lQCZO1SC_!$Xc2CQ!#AU+_!#AUR!%<r'10211000!s'$!sF$L!sFj1!sF7212]Q?U!%<1$^3DP!&6-$^!&i;PP!s=1!&i;3P!&i;5C`O!#xM&!sT0AQC`Q!&i;7!ts%_3ID!#?e$_Q>]g03YTfO!#r'+5!#r'65!#r'/Ca!#r';5!sW-!#r'-5!#r'?RO4QCa!#Bo%6!#r$1!&\i$!%t=$i!&C+1i!&C+4k!-8>G!u1$!&BL~!&BL4!/p@,SCb!-6@'Cb!&>HGtQ1WQ8HQ1qf!/pD&!uX+12Af0fVfNO!/A#A!s+$!-Mu+6!|b'OB!s0,!s-i!s+$!-5,A!/[k:!s+$OOBi2`2W!sv%`i2a3ZL!sG%ai2b3ZL!}3%bi2c2Z!t2%ci2d2E!%F`$di2e3RD!sX%e!/\XmQ!/\X8TQ1Af6f5O3SCcO2SCd!/\_&!0fe~!0fe~!0fe=CcO3O2SCeO!1>{8CdO3SC!2>S$Cf!$$<&!/-A$LQ5{!t:1!/,F1UQ5pp!1Um5p!/]=5Q5}Q5!w]$@!/,E+!te%!#Z},Cc!tX$5vQ2MQ5~Q2Q!0#]&OOfzQ4H!0a,8!/]8Ai2f2d!s>%f!s+$N!-:a$i2g1l!#v;$g!{C%2112I12gfmfKfGf;f7O5Q5Z!zMhI!1R~:EO2SCg!zC'P!zC~!zCT!y}-p+!1K`3!/^t-!zC+G!zC3!y&%!$o9%!zB8gO3SC!&w;$ChOMf0O7f0i2h2H!'5n$hi2i3ms'!s3$iO:i2j2MIpB212ji2k2_!%WR$ki2l4L_mi!s4$l!xR%!#>L,12!s/$!#>J%Li2m3_H!#@#$!%SU$1!sY?0!#5d&2!sLCi2n4DPOS!s4$n!sTEo3_H5!s3$o!sS'1!tO?3!tuH4!tGEp3_H!|1%p!sSEq3_H!|d%q!sSEr3_H!}#%r!sSEs3_H!}r%s!sSEt3ENV!s3$t!vKCi2u3_H!s3%u!vRHk!yJEv4ROO!/{E$vi2w3FR!s3%w!s+$5i2x2HB!s2$xi2y2HK!s2$yi2z2fc!s2$zi2{1F!s1${i2|2t!zA%|i2}2t!xv%}i2~2t!wa%~i302t!w@$30i313s4v!s3$1i322a7!s2$2i332a!so$33i342a!so$34i352a!so$35i362a!so%6i372a!wh$37i382a!wG$38i392a!v1$39i3:2t!sJ%:i3;2t!sJ%;i3<2t!sJ%<i3=2ra!s2$=i3>2d!}[$3>!u1$;i3?2dp!s8$?i3@4file!s4$!#Af$8i3A4rsa!uF%Ai3B2t!sT%Bi3C2g!s2%Ci3D3sp!t?%Di3E2lo!s2$E!sk$Ri3F1s!s7$Fi3G3m!x@%3Gi3H4s0st!s4$!#3$$Wi3I1k!s7$Ig03[2!#6g?!#7n6!#6}~!#6}0Q1ROFei3J6GZSEE!y^$3Jo").
Qed.

(** HarnessPro's L_cframe and L_fdrop, for case 17's [*errnum] in the harness's frame. *)
Hypothesis L_cframe : forall c s m O sp sp' tp lo a n,
  env c s m O sp tp lo -> lo <= bv_unsigned sp' -> bv_unsigned sp' <= a -> a + n <= bv_unsigned sp ->
  client c s sp' a n.
Hypothesis L_fdrop : forall c s s' m m' sp X, frame c s s' m m' sp X ->
  (exists s0 m0 O sp0 tp lo, env c s0 m0 O sp0 tp lo /\ Forall (fun iv => lo <= fst iv /\ snd iv <= bv_unsigned sp) X) ->
  frame c s s' m m' sp [].

Lemma rw_cells_reshape : forall m A cs cs',
  cells_wf cs' -> cells_bytes cs' = cells_bytes cs -> cells_size cs' = cells_size cs ->
  rw_cells psegs m A cs -> rw_cells psegs m A cs'.
Proof. intros m A cs cs' W B S [[_ H1] H2]. split; [split; [exact W | rewrite B; exact H1] | rewrite S; exact H2]. Qed.

Lemma frame_carryX : forall c s s' m m' sp X A cs,
  frame c s s' m m' sp X -> rw_cells psegs m A cs -> bv_unsigned sp <= A ->
  (forall x, A <= x < A + Z.of_nat (cells_size cs) -> outside X x) -> rw_cells psegs m' A cs.
Proof.
  intros c s s' m m' sp X A cs FRM H HA HX.
  pose proof LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L_above & _).
  apply (rw_cells_agree psegs m m' A cs H). intros x Hx. eapply L_above; [exact FRM | lia | apply HX; lia].
Qed.

(** The harness's 16 junk bytes at sp0 - 136 end with [*errnum]'s word (sp0 - 124). *)
Lemma j1_split : forall m A x j1,
  rw_cells psegs m A [C8 x; CB 16 j1] ->
  rw_cells psegs m A [C8 x; CB 12 (firstn 12 j1)] /\ rw_cells psegs m (A + 20) [C4 (le_bytes_to_word (skipn 12 j1))]
  /\ length j1 = 16%nat.
Proof.
  intros m A x j1 H.
  pose proof (proj1 (proj1 H)) as WF. cbn [cells_wf cell_wf] in WF. destruct WF as (_ & LJ & _).
  assert (H' : rw_cells psegs m A ([C8 x; CB 12 (firstn 12 j1)] ++ [CB 4 (skipn 12 j1)])).
  { eapply rw_cells_reshape; [| | | exact H].
    - cbn [cells_wf cell_wf app]. rewrite length_firstn, length_skipn, LJ. repeat split.
    - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. f_equal. apply firstn_skipn.
    - reflexivity. }
  apply rw_cells_app_elim in H' as [H1 H2]. cbn [cells_size csize] in H2. nat_lits H2.
  split; [exact H1|]. split; [|exact LJ].
  eapply rw_cells_reshape; [| | | exact H2].
  - cbn [cells_wf cell_wf]. split; exact I.
  - cbn [cells_bytes cbytes]. rewrite !app_nil_r. apply le4_le_bytes_to_word. rewrite length_skipn. lia.
  - reflexivity.
Qed.

Lemma j1_join : forall m A x j1a v,
  length j1a = 12%nat -> rw_cells psegs m A [C8 x; CB 12 j1a] -> rw_cells psegs m (A + 20) [C4 v] ->
  rw_cells psegs m A [C8 x; CB 16 (j1a ++ le4 v)].
Proof.
  intros m A x j1a v L H1 H2.
  pose proof (rw_cells_app_intro psegs m A [C8 x; CB 12 j1a] [C4 v] H1 ltac:(cbn [cells_size csize]; exact H2)) as H.
  eapply rw_cells_reshape; [| | | exact H].
  - cbn [cells_wf cell_wf]. rewrite length_app, length_le4, L. repeat split.
  - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. reflexivity.
  - reflexivity.
Qed.

(** The harness's world across gzerror(file, &errnum): the call's client write is [*errnum]'s word, inside the
    harness's junk bytes, which stay junk. *)
Lemma hw_errnum : forall c s0st m00 lo sp0 tp rsav s m (r : option G) file dp pre rest m',
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) ->
  frame c s s m m' (wz (bv_unsigned sp0 + -160)) [(bv_unsigned sp0 + -124, bv_unsigned sp0 + -124 + 4)] ->
  env c s m' (owned r) (wz (bv_unsigned sp0 + -160)) tp lo -> gzf s m' file r ->
  (exists v, rw_cells psegs m' (bv_unsigned sp0 + -124) [C4 v]) ->
  hworld c s0st m00 lo sp0 tp rsav s m' r file (dp + zlen pre) rest.
Proof.
  intros until m'. intros HW FRM ENV' GZF' (v & EW).
  destruct HW as (ENV0 & FACC & ENV & GZF & MOK & API & CELLS & DATA & DRNG & CLI & DPOS & DLO & DLEN & LO & AL
                  & SPB).
  pose proof LAWS as (L_mi & L_stk & L_sep & L_perm & L_own & L_push & L_pop & L_fl & L_frefl & L_ftr & L_fmono
                      & L_above & L_csep & L_cw).
  pose proof (stk_lo_nonneg _ _ _ _ (L_stk _ _ _ _ _ _ _ ENV)) as LO0.
  pose proof (STK FGzerror) as STK0.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR.
  assert (SPU : bv_unsigned (wz (bv_unsigned sp0 + -160)) = bv_unsigned sp0 + -160) by (apply unsigned_lit; lia).
  assert (ZP : 0 <= zlen pre) by (unfold zlen; lia).
  assert (ZR : 0 <= zlen rest) by (unfold zlen; lia).
  assert (ZA : zlen (pre ++ rest) = zlen pre + zlen rest) by (unfold zlen; rewrite length_app; lia).
  assert (OUTX : forall x, x < bv_unsigned sp0 + -124 \/ bv_unsigned sp0 + -120 <= x ->
                   outside [(bv_unsigned sp0 + -124, bv_unsigned sp0 + -124 + 4)] x)
    by (intros x Hx; cbn [outside]; split; [lia | exact I]).
  destruct (L_fclient _ _ _ _ _ _ _ _ _ FRM CLI ltac:(intros ? ?; apply OUTX; lia)) as [AG CLI'].
  pose proof (bytes_at_agree psegs _ _ _ _ DATA ltac:(unfold gz_bytes; rewrite length_map; exact AG)) as DATA'.
  rewrite gz_bytes_app in DATA'. apply bytes_at_app in DATA' as [_ DATA'].
  unfold gz_bytes at 1 in DATA'. rewrite length_map in DATA'.
  destruct CELLS as ((z0 & j1 & FR0) & RTPL & (j2 & FRJ) & FR3 & (cb & CELL) & LRS).
  destruct (j1_split _ _ _ _ FR0) as (FRa & _ & LJ1).
  apply (frame_carryX _ _ _ _ _ _ _ _ _ FRM) in FRa;
    [| rewrite SPU; lia | intros x Hx; cbn [cells_size csize] in Hx; nat_lits Hx; apply OUTX; lia].
  replace (bv_unsigned sp0 + -124) with (bv_unsigned sp0 + -144 + 20) in EW by lia.
  pose proof (j1_join _ _ _ (firstn 12 j1) _ ltac:(rewrite length_firstn; lia) FRa EW) as FR0'.
  apply (frame_carryX _ _ _ _ _ _ _ _ _ FRM) in RTPL;
    [| rewrite SPU; lia | intros x Hx; cbn [cells_size csize] in Hx; nat_lits Hx; apply OUTX; lia].
  apply (frame_carryX _ _ _ _ _ _ _ _ _ FRM) in FRJ;
    [| rewrite SPU; lia | intros x Hx; cbn [cells_size csize] in Hx; nat_lits Hx; apply OUTX; lia].
  apply (frame_carryX _ _ _ _ _ _ _ _ _ FRM) in FR3;
    [| rewrite SPU; lia | intros x Hx; cbn [map cells_size csize] in Hx; nat_lits Hx; apply OUTX; lia].
  apply (frame_carryX _ _ _ _ _ _ _ _ _ FRM) in CELL;
    [| rewrite SPU; lia | intros x Hx; cbn [cells_size csize] in Hx; nat_lits Hx; apply OUTX; lia].
  apply Forall_app in DRNG as [_ DRNG].
  unfold HarnessDefs.hworld, hcells.
  split; [exact ENV0|]. split.
  { eapply L_ftr; [exact FACC|].
    apply (L_fdrop _ _ _ _ _ _ [(bv_unsigned sp0 + -124, bv_unsigned sp0 + -124 + 4)]).
    - eapply L_fmono; [exact FRM | rewrite SPU; lia | intros ? Hxx; exact Hxx].
    - exists s0st, m00, [], sp0, tp, lo. split; [exact ENV0 | apply Forall_cons; [cbn [fst snd]; lia | apply Forall_nil]]. }
  split; [exact ENV'|]. split; [exact GZF'|]. split; [exact MOK|]. split; [exact API|].
  split; [split; [do 2 eexists; exact FR0' | split; [exact RTPL | split; [exists j2; exact FRJ | split;
           [exact FR3 | split; [exists cb; exact CELL | exact LRS]]]]]|].
  split; [unfold zlen; exact DATA'|].
  split; [exact DRNG|].
  split; [eapply L_csub; [exact CLI' | lia | lia | lia]|].
  repeat split; try lia; assumption.
Qed.

Lemma cells_size_map_C8 : forall l, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|x l IH]; cbn [map cells_size csize length]; [reflexivity|]. rewrite IH. lia. Qed.

(** Case 17, gzerror(file, &errnum): [errnum] in the harness's frame (s0 - 124); the model is pure.  The frame up
    to sp0 is stack (the 13 saved registers), so [env] holds at sp0 and [*errnum] is the caller's own. *)
Lemma case17 :
  gzerror_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 17.
Proof.
  intros GZERR.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzerror HW) as (ENV & GZF & STKB & AL).
  pose proof HW as (ENV0 & FACC & _ & _ & MOK & API & CELLS & DATA & DRNG & CLI & DPOS & DLO & DLEN & LO & ALG & SPB).
  destruct CELLS as ((z0 & j1 & FR0) & RTPL & (j2 & FRJ) & FR3 & (cb & CELL) & LRS).
  pose proof LAWS as (L_mi & L_stk & L_sep & L_perm & L_own & L_push & L_pop & L_fl & L_frefl & L_ftr & L_fmono
                      & L_above & L_csep & L_cw).
  pose proof (stk_lo_nonneg _ _ _ _ (L_stk _ _ _ _ _ _ _ ENV)) as LO0.
  pose proof (STK FGzerror) as STK0.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR.
  assert (SPU : bv_unsigned (wz (bv_unsigned sp0 + -160)) = bv_unsigned sp0 + -160) by (apply unsigned_lit; lia).
  (* the frame [sp0 - 160, sp0) is stack, so [env] holds at sp0 and the word at sp0 - 124 is the caller's *)
  assert (STKF : stk psegs m (bv_unsigned sp0 + -160) (bv_unsigned sp0)).
  { pose proof (stk_of_rw_cells _ _ _ _ CELL) as K1. pose proof (stk_of_rw_cells _ _ _ _ FR0) as K2.
    pose proof (stk_of_rw_cells _ _ _ _ RTPL) as K3. pose proof (stk_of_rw_cells _ _ _ _ FRJ) as K4.
    pose proof (stk_of_rw_cells _ _ _ _ FR3) as K5. rewrite cells_size_map_C8, LRS in K5.
    cbn [cells_size csize Nat.add] in K1, K2, K3, K4. nat_lits K1. nat_lits K2. nat_lits K3. nat_lits K4.
    nat_lits K5.
    replace (bv_unsigned sp0 + -160 + 16) with (bv_unsigned sp0 + -144) in K1 by lia.
    replace (bv_unsigned sp0 + -144 + 24) with (bv_unsigned sp0 + -120) in K2 by lia.
    replace (bv_unsigned sp0 + -120 + 12 + 4) with (bv_unsigned sp0 + -104) in K4 by lia.
    replace (bv_unsigned sp0 + -104 + 104) with (bv_unsigned sp0) in K5 by lia.
    apply (stk_merge psegs _ _ (bv_unsigned sp0 + -144) _ K1); [| lia].
    apply (stk_merge psegs _ _ (bv_unsigned sp0 + -120) _ K2); [| lia].
    apply (stk_merge psegs _ _ (bv_unsigned sp0 + -120 + 12) _ K3); [| lia].
    apply (stk_merge psegs _ _ (bv_unsigned sp0 + -104) _ K4 K5). lia. }
  pose proof (L_pop _ _ _ _ _ _ _ _ _ _ _ ENV ENV0 ltac:(rewrite SPU; lia) ltac:(rewrite SPU; exact STKF)) as ENVT.
  pose proof (L_cframe _ _ _ _ _ (wz (bv_unsigned sp0 + -160)) _ _ (bv_unsigned sp0 + -124) 4 ENVT
                ltac:(rewrite SPU; lia) ltac:(rewrite SPU; lia) ltac:(lia)) as CLE.
  destruct (j1_split _ _ _ _ FR0) as (_ & FRE & _).
  replace (bv_unsigned sp0 + -144 + 20) with (bv_unsigned sp0 + -124) in FRE by lia.
  change (wz (jt 17)) with (wz 93176).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 3 step. apply evt_done.
  eapply pure_call;
    [eapply (GZERR r file (bv_unsigned sp0 + -124) (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW));
       [ exact ENV | split; [split; [exact GZF | reflexivity] | split; [reflexivity | intros _; split;
                       [exact CLE | eexists; exact FRE]]]
       | exact STKB | exact AL | exact FRM ] |].
  intros ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & EMS & FRM' & ENV' & FRAME' & KEEP' & (GZF' & ERRW & A0')).
  subst ms'.
  replace (bv_unsigned sp0 + -124 =? 0) with false in FRAME' by (symmetry; apply Z.eqb_neq; lia).
  assert (EW : exists v, rw_cells psegs m' (bv_unsigned sp0 + -124) [C4 v]).
  { destruct (snd (gzerror r)) as [e|]; [exists (gzw e); apply ERRW; lia | apply ERRW; lia]. }
  replace (ret_pc (wz 93188)) with (wz 93188) by (apply bv_eq; vm_compute; reflexivity).
  rewrite GRET. apply implM_ret.
  step. apply evt_done.
  replace (dp + zlen (b :: d') - zlen d') with (dp + zlen [b]) by (unfold zlen; cbn [length]; lia).
  pose proof (hw_errnum c s0st m00 lo sp0 tp rsav s m r file dp [b] d' m' HW FRAME' ENV' GZF' EW) as HW'.
  unfold HarnessDefs.at_join.
  exists file, (wz 93188), t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', (wz (dp + zlen [b])), (wz dp), s4v,
    (wz 26), (wz (zlen d')), (wz (Z.of_nat k)), (wz 79), (wz 0x10788), (wz (zlen (b :: d'))), t3', t4', t5', t6',
    F', fc', m'.
  cbn [fst snd].
  split; [exact HW'|]. split; [exact FRM'|]. split; [exact (room_k _ _ ROOM)|]. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* The read side                                                             *)
(* ------------------------------------------------------------------------- *)

(** The read handle's file reads as empty (GzR/GzReadContracts' section variable). *)
Variable rd_eof : St -> Z -> Prop.

(** [case_stmt] given also that the read handle's file is empty ([rd_ok]), which the read API calls take
; the read cases are proved in this form, and
    [case_of_rd] below gives [case_stmt] from it. *)
Definition case_stmt_rd (cs : Z) : Prop :=
  forall (k : nat) (c : Cl) (s0st : St) (m00 : mem) (s : St) (m : mem) (lo : Z) (sp0 gp tp : word)
    (rsav : list word) (r : option G) (file dp b : Z) (d' : list Z)
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  rd_ok rd_eof r s ->
  (k <= 1)%nat -> b mod 26 = cs ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (b :: d') -> frm0 fc ->
  croom k r ->
  implM psegs (run_op_p gops hops gfuel r (fst (dec_op_body cs d'))) s
    (at_join k c s0st m00 lo sp0 gp tp rsav
       (dp + zlen (b :: d') - zlen (snd (dec_op_body cs d'))) (snd (dec_op_body cs d')))
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (dp + 1)) (wz dp) s4v (wz 26) (wz (zlen (b :: d'))) (wz (zlen d')) (wz (Z.of_nat k))
             (wz 79) (wz (bv_unsigned sp0 + -144)) (wz 0x10788) t3 t4 t5 t6)
        F (wz (jt cs)) fc None m (seg_rom psegs)).

(** The read handle's file is empty wherever [env] holds (the instance's env carries the ghost's fd facts for
    every fd). *)
Hypothesis L_rd_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> rd_eof s fd.

(** So [case_stmt_rd] gives [case_stmt]: the case's env gives [rd_ok]. *)
Lemma case_of_rd : forall cs, case_stmt_rd cs ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cs.
Proof.
  intros cs H. intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4
    t5 t6 F fc HK HB HW FRM ROOM.
  pose proof HW as (_ & _ & ENV & _).
  exact (H k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
           (fun g _ _ => L_rd_env _ _ _ _ _ _ _ _ ENV) HK HB HW FRM ROOM).
Qed.

Lemma room_1 : forall (f : option G) (k : nat), croom k f -> gz_room f 1.
Proof.
  intros f k [H _]. eapply gz_room_mono; [| exact H].
  assert (0 <= 2 ^ 61) by (apply Z.pow_nonneg; lia). nia.
Qed.

(** Case 6, gzgetc(file), its result dropped. *)
Lemma case6_rd :
  gzgetc_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    rd_eof ->
  case_stmt_rd 6.
Proof.
  intros GZGETC.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    RDOK HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzgetc HW) as (ENV & GZF & STKB & AL).
  change (wz (jt 6)) with (wz 93244).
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
  replace (ret_pc (wz 93252)) with (wz 93252) by (apply bv_eq; vm_compute; reflexivity).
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
  gzgetc__stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    rd_eof ->
  case_stmt_rd 20.
Proof.
  intros GZGETC.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    RDOK HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzgetc_ HW) as (ENV & GZF & STKB & AL).
  change (wz (jt 20)) with (wz 93192).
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
  replace (ret_pc (wz 93200)) with (wz 93200) by (apply bv_eq; vm_compute; reflexivity).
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
  gzdirect_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    rd_eof ->
  case_stmt_rd 15.
Proof.
  intros GZDIR.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    RDOK HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzdirect HW) as (ENV & GZF & STKB & AL).
  change (wz (jt 15)) with (wz 93096).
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
  replace (ret_pc (wz 93104)) with (wz 93104) by (apply bv_eq; vm_compute; reflexivity).
  cbv beta iota. rewrite GRET. apply implM_ret.
  step. apply evt_done.
  replace (dp + zlen (b :: d') - zlen d') with (dp + zlen [b]) by (unfold zlen; cbn [length]; lia).
  eapply join_gen; [exact HW | exact FRAME' | exact ENV' | exact GZF'
                   | exact (mode_after _ _ _ _ _ _ _ _ GZF GZF' STEP' (hw_mode _ _ _ _ _ _ _ _ _ _ _ _ _ HW))
                   | exact API' | exact FRM'
                   | exact (hroom_after _ _ _ _ _ _ _ _ _ GZF GZF' STEP'
                                       ltac:(split; [lia | apply Z.pow_nonneg; lia]) ROOM)].
Qed.

(** Case 7 from 0x16c80: gzungetc(c, file); a negative result ends the call. *)
Lemma c7_tail : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre rest : list Z) ch
    (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  gzungetc_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    rd_eof ->
  rd_ok rd_eof r s ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) -> frm0 fc ->
  croom k r -> 0 <= ch < 256 ->
  implM psegs (gbind gops (gzungetc gops gfuel ch r) (fun x => match x with (f, rr) => gret gops (f, rr <? 0) end))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest)
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) (wz ch) a1 a2 a3 a4 a5 a6 a7
             (wz (dp + zlen pre)) (wz dp) s4v (wz 26) s11v (wz (zlen rest)) (wz (Z.of_nat k))
             (wz 79) (wz (bv_unsigned sp0 + -144)) (wz 67464) t3 t4 t5 t6)
        F (wz 0x16d38) fc None m (seg_rom psegs)).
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
  replace (ret_pc (wz 93504)) with (wz 93504) by (apply bv_eq; vm_compute; reflexivity).
  cbv beta iota. rewrite GRET. apply implM_ret.
  step. if_cases K; zify_cond K.
  - apply (proj2 (gzw_sign rr RNG')) in K.
    replace (rr <? 0) with true by (symmetry; apply Z.ltb_lt; exact K).
    run_until 94456. apply evt_done.
    eapply (join_stop k c s0st m00 lo sp0 gp tp rsav s m r file dp pre rest s' m' r' file);
      [exact HW | exact FRAME' | exact ENV' | exact GZF' | exact MOK' | exact API' | exact FRM' | exact ROOM'].
  - pose proof (proj1 (gzw_sign rr RNG') K) as K'.
    replace (rr <? 0) with false by (symmetry; apply Z.ltb_ge; exact K').
    run_until 94020. apply evt_done.
    eapply (join_gen k c s0st m00 lo sp0 gp tp rsav s m r file dp pre rest s' m' r' file);
      [exact HW | exact FRAME' | exact ENV' | exact GZF' | exact MOK' | exact API' | exact FRM' | exact ROOM'].
Qed.

(** Case 7, gzungetc(c, file): [c] the operand byte, or 99. *)
Lemma case7_rd :
  gzungetc_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    rd_eof ->
  case_stmt_rd 7.
Proof.
  intros GZUNG.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    RDOK HK HB HW FRM ROOM.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & DATA & DRNG & _ & DPOS & DLO & DLEN & _).
  change (wz (jt 7)) with (wz 93128).
  eapply implM_evt; [| intros ms' HP; exact HP].
  destruct d' as [|e d2].
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op].
    change (zlen (@nil Z)) with 0.
    run_until 0x16d38. apply evt_done.
    replace (dp + zlen [b] - 0) with (dp + zlen [b]) by lia.
    eapply (c7_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b] [] 99); try assumption; lia.
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op].
    pose proof (rd_op1 _ _ _ _ _ DATA) as RD1.
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as ER. cbv beta in ER.
    assert (ZL : zlen (b :: e :: d2) = zlen d2 + 2) by (rewrite !zlen_cons1; lia).
    assert (ZL0 : 0 <= zlen d2) by (unfold zlen; lia).
    assert (ZL1 : zlen (e :: d2) = zlen d2 + 1) by apply zlen_cons1.
    step. if_cases K; zify_cond K; try (exfalso; rewrite ?unsigned_lit in K by lia; lia).
    run_until 0x16d38. apply evt_done.
    rewrite (zxb_wz e) by lia.
    replace (zlen (b :: e :: d2) + -2) with (zlen d2) by lia.
    assert (DP2 : dp + zlen (b :: e :: d2) - zlen d2 = dp + zlen [b; e])
      by (rewrite ZL; change (zlen [b; e]) with 2; lia).
    rewrite DP2.
    eapply (c7_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; e] d2 e); try assumption; lia.
Qed.

(** seqz (sltiu with 1) of a small value: 1 exactly at 0. *)
Lemma sltiu1 : forall v, 0 <= v < 2 ^ 64 -> bv_unsigned (v_sltiu (wz v) 1) = if v =? 0 then 1 else 0.
Proof.
  intros v Hv. unfold v_sltiu. rewrite unsigned_lit by lia.
  replace (bv_wrap 64 1) with 1 by (vm_compute; reflexivity).
  destruct (Z.ltb_spec v 1); destruct (Z.eqb_spec v 0); try lia; vm_compute; reflexivity.
Qed.

(** The cell sizes of cases 3 and 8: [(n + 15) & 496] for a byte [n]. *)
Lemma al496 : forall n, 0 <= n < 256 -> n <= Z.land (n + 15) 496 <= 256 /\ Z.land (n + 15) 496 mod 16 = 0.
Proof.
  intros n Hn.
  assert (Hall : forallb (fun k => (k <=? Z.land (k + 15) 496) && (Z.land (k + 15) 496 <=? 256)
                                   && (Z.land (k + 15) 496 mod 16 =? 0))
                   (map Z.of_nat (seq 0 256)) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in Hall.
  assert (Hk : In n (map Z.of_nat (seq 0 256))).
  { apply in_map_iff. exists (Z.to_nat n). split; [lia|]. apply in_seq. lia. }
  specialize (Hall n Hk). repeat (apply andb_prop in Hall as [Hall ?]).
  rewrite Z.leb_le in *. rewrite Z.eqb_eq in *. lia.
Qed.

(** The cell sizes of cases 3 and 8 on this build: [(n + 16) & 496] for a byte [n]. *)
Lemma al496n : forall n, 0 <= n < 256 -> n + 1 <= Z.land (n + 16) 496 <= 256 /\ Z.land (n + 16) 496 mod 16 = 0.
Proof.
  intros n Hn.
  assert (Hall : forallb (fun k => (k + 1 <=? Z.land (k + 16) 496) && (Z.land (k + 16) 496 <=? 256)
                                   && (Z.land (k + 16) 496 mod 16 =? 0))
                   (map Z.of_nat (seq 0 256)) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in Hall.
  assert (Hk : In n (map Z.of_nat (seq 0 256))).
  { apply in_map_iff. exists (Z.to_nat n). split; [lia|]. apply in_seq. lia. }
  specialize (Hall n Hk). repeat (apply andb_prop in Hall as [Hall ?]).
  rewrite Z.leb_le in *. rewrite Z.eqb_eq in *. lia.
Qed.

(** Case 3 from 0x16c44: a cell of [sz] bytes (rounded up to 16 on the stack, never initialized), gzread into it,
    the cell's end; a negative result ends the call.  gzread's post keeps the cell an array ([rd_arr]), so it pops
    back to free stack. *)
Lemma c3_tail : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre rest : list Z) sz
    (ra t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 s3v s4v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  zrd_keep_law psegs addr zrd dblocks -> zri_keep_law psegs addr zri iblocks ->
  gzread_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    client rd_eof ->
  rd_ok rd_eof r s ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) -> frm0 fc ->
  croom k r -> 0 <= sz < 256 ->
  implM psegs (gbind gops (h_vla_open hops (VNone (vsz1 sz)))
                 (fun _ => gbind gops (gzread gops gfuel r sz)
                             (fun x => match x with (f, rr, _) =>
                                         gbind gops (h_vla_close hops) (fun _ => gret gops (f, rr <? 0)) end)))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest)
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 (wz sz) a3 a4 a5 a6 a7
             (wz (dp + zlen pre)) s3v s4v (wz 26) s11v (wz (zlen rest)) (wz (Z.of_nat k))
             (wz 79) (wz (bv_unsigned sp0 + -144)) (wz 67464) t3 t4 t5 t6)
        F (wz 0x16cfc) fc None m (seg_rom psegs)).
Proof.
  intros until fc. intros ZRDK ZRIK GZREAD RDOK HW FRM ROOM HSZ.
  pose proof HW as (ENV0 & FACC & ENV & GZF & MOK & API & CELLS & DATA & DRNG & CLI & DPOS & DLO & DLEN & LO & ALG
                    & SPB).
  pose proof LAWS as (L_mi & L_stk & L_sep & L_perm & L_own & L_push & L_pop & L_fl & L_frefl & L_ftr & L_fmono
                      & L_above & L_csep & L_cw).
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR.
  pose proof (L_stk _ _ _ _ _ _ _ ENV) as ST.
  pose proof (stk_lo_nonneg _ _ _ _ ST) as LO0.
  pose proof (STK FGzread) as STK0.
  rewrite unsigned_lit in ST by lia.
  pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
  pose proof (munch_refl [(lo, bv_unsigned sp0 + -160)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* the VLA's size: sz + (sz == 0) (harness patch 01) *)
  set (sz1 := sz + (if sz =? 0 then 1 else 0)).
  assert (SZ1 : sz <= sz1 /\ 1 <= sz1 < 256) by (subst sz1; destruct (Z.eqb_spec sz 0); lia).
  assert (SZ1b : sz1 <= sz + 1) by (subst sz1; destruct (Z.eqb_spec sz 0); lia).
  destruct (al496n sz ltac:(lia)) as (AL1 & AL2).
  clear DATA CELLS.
  carve_frame 4096%nat ST.
  eapply implM_evt; [| intros ms' HP; exact HP].
  (* this build's cell: mv s3, sp; addi a0, a2, 16; andi a0, a0, 496; sub a1, sp, a0; lui a0, 1 *)
  do 5 step.
  try rewrite (unsigned_lit (bv_unsigned sp0 + -160)) by lia.
  try rewrite (unsigned_lit sz) by lia.
  try rewrite (unsigned_lit (sz + 16)) by lia.
  try rewrite (unsigned_lit 496) by lia.
  set (al := Z.land (sz + 16) 496) in *.
  try rewrite (unsigned_lit al) by lia.
  lstep.
  rewrite (unsigned_lit (bv_unsigned sp0 + -160)) by lia.
  replace (bv_unsigned sp0 + -160 - 4096) with (bv_unsigned sp0 + -4256) by lia.
  lstep.
  step. if_cases K2; zify_cond K2.
  { exfalso. rewrite !zb_signed, !unsigned_lit in K2 by lia.
    rewrite !(proj2 (Z.ltb_lt _ _)) in K2 by lia. lia. }
  (* the probe piece, the rest of the probed page, the cell and its slack up to the harness's frame *)
  lazymatch type of FR with rw_cells _ ?mm ?A [C8 ?z; CB 4088 ?j] =>
    pose proof (rw_cells_split_CB psegs mm A [C8 z] 4088 j []
                  [Z.to_nat (4088 - al); Z.to_nat sz; Z.to_nat (al - sz)] FR ltac:(cbn [sum_nat]; lia)) as FRS
  end.
  clear FR. cbn [app mk_CB_cells] in FRS.
  lazymatch type of FRS with rw_cells _ ?mm _ (?c0 :: ?c1 :: ?c2 :: ?c3 :: []) =>
    pose proof (rw_cells_app_elim mm _ [c0; c1] [c2; c3] FRS) as [FRP FRC];
    pose proof (rw_cells_app_elim mm _ [c2] [c3] FRC) as [DST REST];
    clear FRS FRC
  end.
  cbn [cells_size csize Nat.add] in DST, REST.
  match type of DST with rw_cells _ _ ?A _ => replace A with (bv_unsigned sp0 + -160 - al) in DST, REST by lia end.
  replace (bv_unsigned sp0 + -160 - al + Z.of_nat (Z.to_nat sz + 0)) with (bv_unsigned sp0 + -160 - al + sz)
    in REST by lia.
  do 3 step. apply evt_done.
  set (A := bv_unsigned sp0 + -160 - al) in *.
  pose proof (rw_cells_CB_len _ _ _ _ DST) as LDST.
  lazymatch type of DST with rw_cells _ ?mm _ [CB _ ?jc] =>
    pose proof (u8arr_of_rw_cells psegs mm A _ _ DST) as UC; set (cel := jc) in *
  end.
  (* the model learns the cell's bytes (whatever the stack held): [vsz1 sz] of them (harness patch 01), the
     call's [sz] and, for sz = 0, the slack's first *)
  assert (SZV : vsz1 sz = sz1) by (unfold vsz1; subst sz1; destruct (Z.eqb_spec sz 0); lia).
  pose proof (rw_cells_bytes_at _ _ _ _ REST) as RB. cbn [cells_bytes cbytes] in RB. rewrite app_nil_r in RB.
  pose proof (rw_cells_CB_len _ _ _ _ REST) as LREST.
  lazymatch type of RB with bytes_at _ _ _ ?jr =>
    eapply (VLA_OPEN _ _ _ _ _ _ A (map bv_unsigned (firstn (Z.to_nat sz1) (cel ++ jr))));
      [ apply vla_none_bytes; [exact (proj1 UC) | rewrite LDST, Z2Nat.id by lia; exact RB]
      | split; [cbv beta iota; unfold zlen; rewrite length_map, length_firstn, length_app, LDST, LREST, SZV; lia
               | apply unsigned_bytes_range] | ]
  end.
  clear RB LREST.
  cbv beta.
  (* env at the cell's stack pointer, the harness's frame still env's, and the handle untouched by the probe *)
  lazymatch goal with |- implM _ _ _ _ (MS _ _ _ _ _ ?mc _) =>
    pose proof (gzf_local c s m mc file r sp0 tp lo ZRDK ZRIK ENV GZF API MU WM ltac:(lia)) as GZF1;
    assert (MU1 : munch ((lo, bv_unsigned (wz (bv_unsigned sp0 + -160))) :: fp_of addr (owned r)) m mc)
      by (rewrite unsigned_lit by lia; apply (munch_weaken [(lo, bv_unsigned sp0 + -160)]);
          [intros ? [Hx _]; split; [exact Hx | exact I] | assumption])
  end.
  pose proof (L_push _ _ _ _ _ _ (wz A) _ _ ENV ltac:(rewrite !unsigned_lit by lia; lia) MU1 WM MI) as ENVA.
  pose proof (proj1 (L_own _ _ _ _ _ _ _ _ ENV MU1 WM MI)) as ENV1.
  pose proof (L_cframe _ _ _ _ _ (wz A) _ _ A sz ENV1 ltac:(rewrite unsigned_lit by lia; lia)
                ltac:(rewrite unsigned_lit by lia; lia) ltac:(rewrite unsigned_lit by lia; lia)) as CLA.
  pose proof (gz_room_mono r (Z.of_nat k * 2 ^ 61 + 2 ^ 32) sz
                ltac:(assert (0 <= 2 ^ 61) by (apply Z.pow_nonneg; lia); nia) (proj1 ROOM)) as ROOMS.
  eapply igb.
  { eapply (GZREAD r file A sz ltac:(lia) API ROOMS).
    - exact ENVA.
    - split; [split; [exact GZF1 | reflexivity] |].
      split; [reflexivity |]. split; [reflexivity |]. split; [| exact RDOK].
      split; [lia |]. split; [lia |]. split; [exact CLA |]. exists cel. split; [lia | exact UC].
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. Z.div_mod_to_equations. lia.
    - exact FRM. }
  intros [[r' rr] byts] s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & ((RES' & RNG' & STEP' & API') & RD' & BYT & (bs' & LBS'
                    & UBS'))).
  subst ms'. cbn [fst snd] in ENV', RES', RNG', STEP', API', RD'.
  pose proof (gzf_after _ _ _ _ _ _ (r', rr) _ _ GZF1 RES' STEP') as GZF'. cbn [fst] in GZF'.
  pose proof (mode_after _ _ _ _ _ _ _ _ GZF1 GZF' STEP' MOK) as MOK'.
  pose proof (hroom_after _ _ _ _ _ _ _ _ _ GZF1 GZF' STEP' ltac:(lia) ROOM) as ROOM'.
  destruct RES' as [A0 _]. cbn [snd] in A0. subst a0'.
  (* the frame since the case's start; env back at the harness's stack pointer once the cell is popped *)
  lazymatch type of FRAME' with frame _ _ _ ?mc _ _ _ =>
    pose proof (L_fl c s m mc (wz (bv_unsigned sp0 + -160)) [] lo ltac:(rewrite unsigned_lit by lia; exact MU) WM ltac:(do 3 eexists; split; [eassumption| lia]))
      as FA end.
  pose proof (L_ftr _ _ _ _ _ _ _ _ _ FA
                (L_fdrop _ _ _ _ _ _ [(A, A + sz)]
                   (L_fmono _ _ _ _ _ (wz (bv_unsigned sp0 + -160)) _ _ _ FRAME'
                      ltac:(rewrite !unsigned_lit by lia; lia) ltac:(intros ? Hxx; exact Hxx))
                   ltac:(exists s0st, m00, [], sp0, tp, lo; split; [exact ENV0 | apply Forall_cons;
                           [cbn [fst snd]; rewrite unsigned_lit by lia; lia | apply Forall_nil]])))
    as FRAMEC.
  apply (frame_carryX _ _ _ _ _ _ _ _ _ FRAME') in REST;
    [| rewrite unsigned_lit by lia; lia | intros x Hx; cbn [outside]; split; [lia | exact I]].
  assert (ENV2 : env c s' m' (owned r') (wz (bv_unsigned sp0 + -160)) tp lo).
  { eapply L_pop; [exact ENV' | exact ENV | rewrite !unsigned_lit by lia; lia |].
    rewrite !unsigned_lit by lia.
    pose proof (stk_of_rw_cells _ _ _ _ (rw_cells_of_u8arr psegs _ _ _ UBS')) as KS1.
    pose proof (stk_of_rw_cells _ _ _ _ REST) as KS2.
    cbn [cells_size csize Nat.add] in KS1, KS2. rewrite Nat.add_0_r in KS1, KS2.
    replace (A + Z.of_nat (length bs')) with (A + sz) in KS1 by lia.
    replace (A + sz + Z.of_nat (Z.to_nat (al - sz))) with (bv_unsigned sp0 + -160) in KS2 by (subst A; lia).
    apply (stk_merge psegs _ _ (A + sz) _ KS1 KS2). lia. }
  (* the cell's end, then the join or (r < 0) the exit *)
  replace (ret_pc (wz 93480)) with (wz 93480) by (apply bv_eq; vm_compute; reflexivity).
  cbv beta iota. apply VLA_CLOSE. cbv beta. rewrite GRET. apply implM_ret.
  step. step. if_cases K; zify_cond K.
  - apply (proj2 (gzw_sign rr RNG')) in K.
    replace (rr <? 0) with true by (symmetry; apply Z.ltb_lt; exact K).
    run_until 94456. apply evt_done.
    eapply (join_stop k c s0st m00 lo sp0 gp tp rsav s m r file dp pre rest s' m' r' file);
      [exact HW | exact FRAMEC | exact ENV2 | exact GZF' | exact MOK' | exact API' | exact FRM' | exact ROOM'].
  - pose proof (proj1 (gzw_sign rr RNG') K) as K'.
    replace (rr <? 0) with false by (symmetry; apply Z.ltb_ge; exact K').
    run_until 94020. apply evt_done.
    eapply (join_gen k c s0st m00 lo sp0 gp tp rsav s m r file dp pre rest s' m' r' file);
      [exact HW | exact FRAMEC | exact ENV2 | exact GZF' | exact MOK' | exact API' | exact FRM' | exact ROOM'].
Qed.

(** Case 3, gzread(file, cell, sz): [sz] the operand byte, or 8; the cell is never initialized. *)
Lemma case3_rd :
  zrd_keep_law psegs addr zrd dblocks -> zri_keep_law psegs addr zri iblocks ->
  gzread_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    client rd_eof ->
  case_stmt_rd 3.
Proof.
  intros ZRDK ZRIK GZREAD.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    RDOK HK HB HW FRM ROOM.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & DATA & DRNG & _ & DPOS & DLO & DLEN & _).
  change (wz (jt 3)) with (wz 93108).
  eapply implM_evt; [| intros ms' HP; exact HP].
  destruct d' as [|e d2].
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op].
    change (zlen (@nil Z)) with 0.
    run_until 0x16cfc. apply evt_done.
    replace (dp + zlen [b] - 0) with (dp + zlen [b]) by lia.
    eapply (c3_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b] [] 8); try assumption; lia.
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op].
    pose proof (rd_op1 _ _ _ _ _ DATA) as RD1.
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as ER. cbv beta in ER.
    assert (ZL : zlen (b :: e :: d2) = zlen d2 + 2) by (rewrite !zlen_cons1; lia).
    assert (ZL0 : 0 <= zlen d2) by (unfold zlen; lia).
    assert (ZL1 : zlen (e :: d2) = zlen d2 + 1) by apply zlen_cons1.
    step. if_cases K; zify_cond K; try (exfalso; rewrite ?unsigned_lit in K by lia; lia).
    run_until 0x16cfc. apply evt_done.
    rewrite (zxb_wz e) by lia.
    replace (zlen (b :: e :: d2) + -2) with (zlen d2) by lia.
    assert (DP2 : dp + zlen (b :: e :: d2) - zlen d2 = dp + zlen [b; e])
      by (rewrite ZL; change (zlen [b; e]) with 2; lia).
    rewrite DP2.
    eapply (c3_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; e] d2 e); try assumption; lia.
Qed.

(** Case 8 from 0x16d14: a cell of [sz] bytes (rounded up to 16 on the stack, never initialized), gzgets into it,
    the cell's end; the result is dropped. *)
Lemma c8_tail : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre rest : list Z) sz
    (ra t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 s3v s4v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  zrd_keep_law psegs addr zrd dblocks -> zri_keep_law psegs addr zri iblocks ->
  gzgets_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    client rd_eof ->
  rd_ok rd_eof r s ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) -> frm0 fc ->
  croom k r -> 0 <= sz < 256 ->
  implM psegs (gbind gops (h_vla_open hops (VNone (vsz1 sz)))
                 (fun _ => gbind gops (gzgets gops gfuel r sz)
                             (fun x => match x with (f, _) =>
                                         gbind gops (h_vla_close hops) (fun _ => gret gops (f, false)) end)))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest)
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 (wz sz) a3 a4 a5 a6 a7
             (wz (dp + zlen pre)) s3v s4v (wz 26) s11v (wz (zlen rest)) (wz (Z.of_nat k))
             (wz 79) (wz (bv_unsigned sp0 + -144)) (wz 67464) t3 t4 t5 t6)
        F (wz 0x16de4) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_HarnessCaseR ()) [] "#HxTp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op%Pp%Qp%Rp%Sp%Tp'2p'3p'4p'5g004DS10p,2Clp,2Stg004cS11g005FS12g005dS13Q!s%1g006IS14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;g006nS1<Q11Q12Q!sP%=O1S1>O1pB1000S1?!tM$Q1?g007PS1@Q1;!s%%g007nS1AQ1;O1Q1<g008Np,3ptrp,2DSp,2ISO3S1BO1S1CQ1@!s%$AQ1@O1!s-,!sw,!s%Pg009eQ!v#$:QS1D!uv$!un&EO1S1FQ1;O2S1G!uU'!uu$HO1S1Ig03\Rg001QS1J!u%04addrp,3zrdp,7dblocksO6g03^4Q!sR-I!sR0ip,7i!sR-_V!sR$2St!v-3!x@&4gopsp,5gfuelg002gp,8stack_of!tT2!t-%5d_tinp,6d_toutp,5i!s7&i!s7&!t|'!tZ,p,3envp,5framep,6clientp,6rd_eofOGg03a<S1K!tz:!sN&fLfSO7g00=fS1L!uN@!u/%8GZ_STACK!u:|fWfVfUfRfQfOfNfTfSfMfLfKg03b\S1MQ1@fJfIO3OOg00?cS1Nf5O1g00A5!u23fZfOO5g00BQS1Og00PQS1Pg00PmS1QfKO2g00QKS1RfKg00=HS1S!}$'!|]$TO1S1UO1S1VO2O2f3Q!vD~!vDP[fZfY!vH$SfRfXfWfQfPfOQ!v?%NfMO3OOQ1O!sf%f\f[fZg00BlS1Wg00CLS1X!u;%Q1@O2S1YO1S1ZfVfTfWO7!s`$!tB%!sb$YfZfXfVQ1WQ1X!~O%O2S1[O1S1\!sU&!t7&YfXg00ClS1]!vD5!uW5fRO6g00EGS1^Q1:g00EmS1_g00FJS1`Q1:fVO2S1ag00G4S1b!#5o1Q!~s%cO1S1dO1!#3-$eO1S1fO2O2S1g!uH+g00GRS1h!}y=!}UjfYfXfQfROB!tD%HkS1i!z[4RO4!sE%JHS1j!sE=KdS1kfXfVfSO3!s9%MAS1lQ1JfXfPg00NXS1m!xi&OfNO3S1nO1!sf'P0S1o!#7K&OQ1PQ1Qf0O2S1pQ1Rf0Q1!w#$qO2S1ri201xpB0120S1sQ1n!tA$!z6,\fYQ1g!tD$QgS1t!s{$nO2S1uO5!t,$RQ1QfPO2!t:'_fPQ1uO2fW!s:&RQ1ug00S<S1vQ!}#&!#8-%w!s6$D!s%-!s?&xO1S1yO1S1zO1S1{O2S1|!t2-Q1_fW!}/-O2Q!~%,!s%8U!yB%O1S1}!s1'O1S1~O1S20O2Q1a!t-$g00<NS21Q1@g00<hS22Q1a!t+$7O1S23O2Q1QO3!tV$aQ1vQ!u<3EO1S24O1S25O1S26O1S27O2S28O2!s$?g00SYS29!#=>%J!}0$Cg00U0S2:O2S2;g01@SS2<g00VmS2=!sQ$O1!{?6gops!#=1'2;g03c9S2>Q!sZ-4hopsg03dZS2?g03f;S2@fN!v7$3!sb,<Q!t6EXQ1CQ1<!s['O1S2AO2S2B!tI%gTS2C!smD!#<4&fTfOO8Q2B!s~&2A!sa'Q2;O2S2Df0!teGg01mVS2E!tR%hk!ur4O2S2FQ2Eg01EPS2G!u_E!wH$FdS2H!tg$:f2g01NZS2IO4O7pB0000O9S2Ji211fi221on2001120000120121122!|~&2KO9!sZ'fZg00[YS2!#9f~!#9fM^f]f\f[fX!#=6%TQ1_fQQ!~_$fPO2O2S2MfOOMg00^1S2Ng00_ES2OfMQ1^Q1:!}[$`Q1:fWO2S2PQ!#7F$!ss$LfKfJfW!sO%fRO2S2QfIfH!s7&NO2fGfFfEfDfC!st&2MO2fBfA!t''!~K%D!s+'!#3=$2RO1S2S!{$$2S2Tf@!sU'!u,$OO2O2Q!#9m&`YS2Uf^O1!s:'!#4:3!}u$VO1S2W!#36%2S2X!uU,2PQ!#:=1!sT%Y!#3b%2ZO1S2[!tD,!#4R0D!s21!s%+8!sc%\!#4T+!s$-2S2]f?f>f=f<OOf;!t#4D!sy7!s5+3Q!#4H$^!t2%_!t$,S2`O1S2a!t:1bf:g00bRS2cQ1;O1S2dfYg00c4S2eQ1JO1O7O7f0!#>L%!yL$Q1ZfXfVfY!#?=0_f^f\f]f[fYQ!#?&0_f\f[Q!#>}IUO6!yw3YO2S2f!yw&S2gfWfZ!t-$Q!#>:~!#>:&\f[fTfUOB!t?$!#>54UO4!s@$j!s@<kf[fYfVO3!s4$lQ1Jf[fSQ!#=y'RfQO3S2h!#=y%Q!#=t%sQ2h!#=D1_f\Q2gfS!{W%Q2hO2S2i!#=?-S!#=?-SQ2iO2fZ!#=?'2iQ!#<U3Z!#<U020O2Q2f!sK%21!t5$2Q2fQ!#;`/2fQ!#;5B!y2/`f_f]!y6$Z!y22`!yh%!y2IV!y25ZO2S2j!y2+kfXf[!y2~!y22]f\fUfV!y2<V!y2<!s@'kf\fZfW!y2/\fT!y2,SfRO3S2l!y25l!y22`f]Q2kfT!y2'lO2S2m!y2/T!y2/TQ2mO2f[!y2,m!y25[!y27j!y23j!y22j!y2BQ!#A:,2;!#?hH!#@x'Q!#@s5Q2?Q2@fRO1!#@iS2B!sz$!#@LMXfSO8Q!#=r/^Q!#=m~!#=mNbfa!|{$\!#P_%XQ1_fU!#;f%T!|2%nfSOMQ2NQ2OfQ!|^3[O2S2o!#=c&ZfYfPfOfNf[!#=R%VO2S2pfMfLQ2QfKfJfIfHfG!#=\&nO2fFfEQ2TfD!#=2/SO!#;l+2UfbO1O2Q!#<[/oQ!#<9%2]fCfBfAf@OOf?Q2bf>Q2df]Q!#:01!#3b%bfaf_f`f^f\!#3b1cf`f_!#3bJY!#3b4]O2S2q!#3b'rf[f^!#3b~!#3b0`f_fXfY!#3b;Y!#3b;!s@'kf_f]fZ!#3b-_fW!#3b+VfUO3S2s!#3b4s!#3b1cf`Q2rfW!#3b&sO2S2t!#3b-W!#3b-WQ2tO2f^!#3b+t!#3b4^!#3b6q!#3b2q!#3b1q!#3bB!xl+dfaf`!xlKZ!xl5^O2S2u!xl+vf\f_!xl~!xl2af`fYfZ!xl<Z!xl<!s@'k!{z$[!xl/`fX!xl,WfVO3S2w!xl5w!xl2dfaQ2vfX!xl'wO2S2x!xl/X!xl/XQ2xO2f_!xl,x!xl5_!xl7u!xl3u!xl2u!xl@!#9NzV!#9N~!#9N'\fW!#9N2b!#9N~!#9NOffefd!#6O$!#I{&_fY!#8&%X!|0%yfW!#9N'U!|\3_O2S2z!#9N&^f]fTfSfRf_!#9N%ZO2S2{fQfPQ2pfOfN!#gL$!#9$&yO2fJfIQ2T!#PT&!tJ&WO!#9N/f!#9N4z!#9N,!#Q+%OOfCQ2bfBQ2!{B$!#LX5ffcfb!#3DJ\!#3D4`O2!uc,a!#3>~!#3>0dfcf\f]!#3>;]!#3>;!s@'kfcfaf^!#3>-cf[!#3>+ZfYO3S2|!#3>4|!#3>1gfd!v53aO2S2}!v8'[!#3X&|O2S2~!#3X-[!#3X-[Q2~O2fb!#3X+~!#3X4b!#3X6}!#3X2}!#3X1}!#3X@!w|~!w|/efdf]f^!w|<^!w|<!s@'kfdfbf_!w|/df\!w|,[fZO3S30!w|430!w|2hfe!w|3bO2S31!w|'\!w|&30O2S32!w|/\!w|/\Q32O2fc!w|+32!w|5c!w|631!w|231!w|131!w|>!#8TzZ!#8T~!#8T'`f[!#8T2f!#8T~!#8TOjfifhfgfdfc!#K0$Q1_f]!#70%\O2O2S33f[!#8T'Y!y_3cO2S34!y_'bfa!#b^%c!#8T%^O2S35fUfTQ2{fSfR!#u\&!sm$33O2fNfMQ2TfL!#8T/!#_j-2Ufj!#8T334!#8T,!#K|%OOfGQ2bfFQ2dfe!#8T0!~T~!~T,gfff_f`!~T<a!~T<!s@'kfgfefb!~T/gf_!~T,^f]O3S36!~T56!~T2kfh!ws3eO2S37!ws'_!~T'6O2S38!~T/_!~T/_Q38O2ff!~T,8!~T5f!~T77!~T37!~T27!~T?!va9b!va<!s@'kfhfffc!va/hf`!va,_f^O3S39!va59!va2lfi!va3fO2S3:!va'`!va'9O2S3;!va/`!va/`Q3;O2fg!va,;!va5g!va7:!va3:!va2:!va<!#65z^!#65~!#65'df_!#652j!#65~!#65Onfmflfkfh!~P$efdQ1_fa!#4i%`O2O2S3<f_!#65']!y]3gO2S3=!y]'ff!$'J$Zfg!#65%bO2S3>fYfXQ35!#r/&fS!#65&<O2fRfQQ2TfP!#65/_O!#65/n!#654=!#65,!#Hc%OOfKQ2bfJQ2dfi!#652!}95d!}9<e!}9+kfiff!}9/kfc!}9,bfaO3S3?!}95?!}92ofl!vZ3iO2S3@!vZ'c!}9'?O2S3A!}9/c!}9/cQ3AO2fj!}9,A!}95j!}97@!}93@!}92@!}9=!vE9f!vE+lfjfg!vE/lfd!vE,cfbO3S3B!vE5B!vE2pfm!vE3jO2S3C!vE'd!vE'BO2S3D!vE/d!vE/dQ3DO2fk!vE,D!vE5k!vE7C!vE3C!vE2C!vE:!#4Vzb!#4V~!#4V'hfc!#4V2n!#4V~!#4VOrfqfpfoflfk!#Cq$Q1_fe!#32%dO2O2S3Efc!#4V'a!y[3kO2S3F!y['jfi!#V-%k!#4V%fO2S3Gf]f\Q3>!#hp&!#~f&Q3E!#~}$Q2TfT!#4V/cO!#4V/r!#4V4F!#4V,!#De%OOfOQ2bfNQ2dfm!#4V2!|u5h!|u+ofmfj!|u/ofg!|u,ffeO3S3H!|u5H!|u2sfp!v@3mO2S3I!v@'g!|u'HO2S3J!|u/g!|u/gQ3JO2fn!|u,J!|u5n!|u7I!|u3I!|u2I!|u;!v%%pfnfk!v%/pfh!v%,gffO3S3K!v%5K!v%2tfq!v%3nO2S3L!v%'h!v%'KO2S3M!v%/h!v%/hQ3MO2fo!v%,M!v%5o!v%7L!v%3L!v%2L!v%8!#3vzf!#3v~!#3v'lfg!#3v2r!#3v~!#3vOvfuf!|4$fo!#AZ$Q1_fi!~R&hO2O2S3Nfg!#3v'!#W>3oO2S3O!yY'nfm!#QP%o!#3v%jO2S3Pfaf`Q3G!#c@&!#ty&Q3N!#u8$Q2TfX!#3v/gO!#3v/v!#3v4O!#3v,!#BN%OOfSQ2bfRQ2dfq!#3v2kfrfpfm!|Y/sfk!|Y,jfiO3S3Q!|Y5Q!|Y2wft!u~3qO2S3R!u~'k!|Y'QO2S3S!|Y/k!|Y/kQ3SO2fr!|Y,S!|Y5r!|Y7R!|Y3R!|Y2R!|Y9!uq+tfl!uq,kfjO3S3T!uq5T!uq2xfu!uq3rO2S3U!uq'l!uq'TO2S3V!uq/l!uq/lQ3VO2fs!uq,V!uq5s!uq7U!uq3U!uq2U!uq6!#3Jzj!#3J~!#3J'pfk!#3J2v!#3J~!#3JOzfyfxfwftfs!#@N$Q1_fm!}~&lO2O2S3Wfk!#3J'!#TQ3sO2S3X!yW'rfq!#Ne%s!#3J%nO2S3YfefdQ3P!#^6&!#nu&Q3W!#o4$Q2Tf\!#3J/kO!#3J/z!#3J4X!#3J,!#AB%OOfWQ2bfVQ2dfu!#3J2!|I$vfn!|I,mflO3!|F4!sB%nfmO3S3Z!|R2{fx!uy3uO2S3[!uy'o!|R'ZO2S3\!|R/o!|R/oQ3\O2fv!|R,\!|R5v!|R7[!|R3[!|R2[!|R7!uX5ofnO3S3]!uX2|fy!uX3vO2S3^!uX'p!uX']O2S3_!uX/p!uX/pQ3_O2fw!uX,_!uX5w!uX7^!uX3^!uX2^!uX4!#3&zn!#3&~!#3&'tfo!#3&2z!#3&~!#3&O~f}f|f{fxfw!#?Z$Q1_fq!}^&pO2O2S3`fo!#3&'!#R{3wO2S3a!yU'vfu!#M9%w!#3&%rO2S3bfifhQ3Y!#['&!#iK&Q3`!#ib$Q2Tf`!#3&/oO!#3&/~!#3&4a!#3&,!#@N%OOf[Q2bfZQ2dfy!#3&2!|01qfpO3!|,1p+01@f|!uY3yO2S3c!uY's!|0&!sl%rfqO3O2S3d!|9/s!|9/sQ3dO2fz!|9,d!|95z!|97c!|93c!|92c!|95!uE2Af}!uE3zO2S3e!uE't!uE0sfr!uE%f!uE/t!uE/tQ3fO2f{!uE,f!uE5{!uE7e!uE3e!uE2e!uE2!~V{r!~V~!~V,xfs!~V3~!~V~!~VPp+01Cp+01B!y;$!{_&f{!#>r$Q1_fu!}>&tO!~b$gfs!~b+!#Qe3{O2S3h!yh'zfy!#K}%{!~b&vO2S3ifmflQ3b!#Y7&!#ex&Q3g!#f7$Q2T!$%K+!tJ$sO!~b/!u&$!~e5h!~e-!#?i%OOf_Q2bf^Q2df}!$-B2!uy3@!uE3!{3$!#4~%!|+0uftO3O!#}l/w!|%/w!sT0vfu!|Z%jO2f~!|=,j!|=5~!|=6!tZ%}O2S3k!|G3k!|G2k!|G3!tn+x!tn/x!tn0wfv!tn%lO2!u~$!tq,l!tq4!sG$!tt<~O2S3m!tt3m!tt2m!tt0!~;{v!~;~!~;,|fw!~;2!yf$!~>~!~>TGp+01Fp+01Ep+01D!~H-~f}f|Q1_fy!|x&x!~D%nfw!~D+!#P]2!y9&S3!$L0'~f}!#Jz$!|T-!#9T$pfqfpQ3i!#Wc&!#cl&Q3n!#d'$Q2T!#|C+!tP$w!~J4G!~J5!$L6-!#?1%OOfcQ2bfbQ2dp+01B!#>42!{m$z!{m/{!{m0zfy!{m%q!{m%C!{m,q!{m8C!{m;!tM$O2S3r!{p3r!{p2r!{p1!th+|!th0{fz!th%s!th%D!th,s!th8D!th?CO2S3t!th3t!th2t!th-!}X{z!}X~!}X+!{T$f{!}[6G!}[~!}[TKp+01Jp+01Ip+01Hp!}e0!#=9,Q1_f}!|:&|!}d%uf{!}d+y!}d6DO2S3v!}d&!su,!#Ib$!sG$!}j&~O2S3wfuftQ3p!#V'&!#a`&Q3u!#aw$Q2T!#y9+!tV${!}j4K!}j5v!}j-!#>9%OOfgQ2bff!}j&F!}j3!{s$~!{s0}f|O3!u?'F!{p+!sI/~f}O!{3$!|%6G!|%?FO2S3x!|%3x!|%2x!|%/!tL4p!#6W$!tO<H!tO?GO2S3y!tO3y!tO2y!tO+!}P{~!}P~!}P0!{I$@!}S6K!}S~!}STOp+01Np+01Mp+01Lp!}]0!#<N,!xR&B!y#%p+01A!}Y%z!u^%!}\'}!}\6HO2S3{!}\-!s~%!#H\$!sG$!s[%p!#7j&|fyfxQ3w!#T`&!#_u&Q3z!#`4$Q2T!#v\+!t_'@!}b4O!}b5{!}b-!#=Q%OOfkQ2bfj!}b&J!#<N5!{l1!#4^$!{o<K!{o?JO2S3!$Jw23!$Jw13!$Jw+!t'3L!t'?KO2S3~!t'3~!t'2~!t'&!|rz!x5%!|u~!|u/!zk$D!|u6O!|u~!|uTSp+01Rp+01Qp+01Pp!}#0!#;h,!xS&F!{<,E!|u$40!u^%!|u&p!}A%!|x4LO2S41!|x-!t%,!#G>&!sM$!|~,GO2S42f}f|Q3!#R|'!#]q&Q40!#^0$Q2T!#s~+!th'D!|~4S!|~441!|~-!#<e%OOfoQ2bfn!|~&N!#;b6!v#&N!{T?M!|-'!{Q+!sA+NO2S43!{^143!{^'!sY8OO2S44!sY24!sY$!|7~G!|7~!|70!z,$H!|76S!|7~!|7TWp+01Vp+01!yg$Tp!|A0!#:L,!y6&J!zM,I!|7%5!u^%!|7-F!|76PO2S46!|7-!t%,!#Er1P!|:,KO2S47p!#F/+4!#VT$!#h1&!|C'5!#[i$Q2T!#p|+!tt'H!|C4W!|C56!|C-!#;I%OOfsQ2bfr!|C&R!|C2!{65QO2!{31!s@+RO2!{=$p,4LAWSg00dR!$Qf3!xi-!wt8O8!%@]$en!sa83envO5S4!sL&gM!sL@9!sL%hh!tR@O5S4:!sP%jI!ss:4S4;!sI%ke!uJKO7S4<!s[%mF!s[CO6S4=!sS%nb!uK@>!sL$10=!sL<!tO+6S4?!sT%1`!sQ&!sK$!sE&3S4@!sE%3B!sE9A!sE%4e!sE9!%JX$16G!sE9C!sE%7j!vMB!xi'6S4Dg019L!uPD!sZ,7S4EO2S4FO2S4GO2S4HO2S4IO2S4JO2S4!|l$LO2S4MO2S4NO2S4OO2S4!}b$Q!#7&}L!#7&~!#7&-Rp+01M!#7&5X!#7&~!#7&R\p+01[p+01Zp+01Yp!#794!#@^$!#7&%O!#54+N!#7&$!u^&!#7&,K!#7&5UO2S4S!#7&,!t%,!#V,1U!#7&+!x{$!sO$!#Jc$!s@,!yQ$!tq$!#V\9!#7C$R!#g1%f~Q2T!#Ku+!u8'M!#7F3\!#7F4S!#7F,!#Ak%OOfxQ2bfw!#7F%W!#7F148Q4QQ1OQ49Q4P!{3~P!{3~!{30!y%$Q!{36\!{3~!{3T`p+0!ze%^p+01]p!{=0Xp!#?Z'!{3&S!xy,R!{3%!u^&!{3-O!{36YO2S4W!{3-!t%,!#Se1Y!zq,TO2S4!sO$!#Hv$Q!{@%!#T/9!z~%V!#dX%p!#kS$!sW$B!{+3Q!{+4`!{+5W!{+,p!#jW/OOf|Q2bf{!{2&[!{23!{%$1OQ4:Q4O!{2~T!{2~!{20!y$$U!{26`!{2~!{2T!wS$cp+01bp+01ap!{<0!#7],!{2&W!y#,V!{2%!{[$U!{2/S!{26]O2S4Z!{2-!t%,!#Qz1]!{2,XO2S4!sJ$!#Gq$Q!{?%!#RD9!{2%Y!t,%!{Q%!{2&F!{23U!{24d!{25Z!{21!#8P2O!tb$AQ2!vW$@!{>&_!{>3!{5$1OQ4;Q4N!{>~X!{>~!{>0!y4$Y!{>6d!{>~!{>Thp+01gp+01fp+01ep!{H0!#7h,!{>&[!y3,Z!{>%!z_$Y!{>/W!{>6aO2S4]!{>-!t%,!#@n1a!{>,\O2S4!vf$!#A'%!{K%!#QK9!{>%\!t,%!{]%!{>&J!{>3Y!{>4h!{>5]!{>1!#8h2!{>%E!{>&D!{>&c!{>3!{5$1OQ4<Q4M!{>~\!{>~!{>0!ue$]!{>6h!{>~!{>T!ty$kp+01jp+01ip!{H0!#7t,!{>&_!y3,^!{>%!s=$]!{>/[!{>6eO2S4`!{>-!t%,!#@y1e!{>,`O2S4!|o$!#A6%!{K%!#IZ2p+01!%Ne&4_!t,%!{]%!{>&N!{>3]!{>4l!{>5`!{>1!#8t2!{>%I!{>&H!{>&g!{>3!{5$1OQ4=Q4L!{>~`!{>~!{>0!y4$a!{>6l!{>~!{>S20p+01op+01np+01mp!{H0!#7t,!{>&c!y3,b!{>%!#8+$!{>/_!{>6iO2S4c!{>-!t%,!#A,1i!{>,dO2S4!#F5$p+01ZQ!{K%!#Ie2p!#Pe+Q4b!#Q6-!{>&R!{>3a!{>320!{>5c!{>1!#8t2!{>%M!{>&L!{>&k!{>3!{5$1OQ4>Q4K!{>~d!{>~!{>0!y4$e!{>520!{>~!{>T4p+023p+022p+021p!{H0!#7t,!{>&g!y3,!za$S4e!u^%!{>-c!{>6mO2S4f!{>-!t%,!#A,1m!{>,hO2S4!{b$!#AB%!{K%!#Iq2p!#Pp+Q4e!#QA-!{>&V!{>3e!{>44!{>5f!{>1!#8t2!{>%Q!{>&P!{>&o!{>3!{5$1OQ4?Q4J!{>~h!{>~!{>0!y4$i!{>64!{>~!{>T8p+027p+026p+025!{H0!#7t-!{>&k!y3,j!{>%h!u^%!{>-g!{>521O2S4i!{>,!t%-!#A,021!{>,lO2S4!~~$!#AB%!{K%!#Iq2p!#P|+Q4h!#QM-!{>&Z!{>3i!{>48!{>5i!{>1!#8t2!{>%U!{>&T!{>%23!{>3!{5$1OQ4@Q4I!{>~l!{>~!{>/!y4$1m!{>68!{>~!{>T<p+02;p+02!z=$9!{H1!#7t,!{>&o!y3,n!{>%k!u^%!{>-k!{>65O2S4l!{>-!t%+!#A,125!{>+20O2S4mp!#AB+!{K%!#Iq2p!#P|+Q4k!#QM-!{>&^!{>3m!{>4<!{>5l!{>1!#8t2!{>%Y!{>&X!{>&7!{>3!{5$1OQ4AQ4H!{>}20!{>~!{>0!y4$1!{>6<!{>~!{>T!v2$?p+02>p+02=p!{H0!#7t,!{>%23!y3+22!{>%n!u^%!{>-o!{>69O2S4o!{>-!t%+!#A,129!{>,4O2S4pp!#AB+!{K%!#Iq2p!#P|+Q4n!#QM-!{>&b!{>221!{>4@!{>5o!{>1!#8t2!{>%]!{>&\!{>&;!{>3!{5$1OQ4BQ4G!{>~4!{>~!{>0!#4U%!{>5@!{>~!{>TDp+02Cp+02Bp+02Ap!{H0!#7t,!{>&7!y3,6!{>%q!u^%!{>,23!{>6=O2S4r!{>-!t%,!#A,02=!{>,8O2S4sp!#AB+!{K%!#Iq2p!#P|+Q4q!#QM-!{>&f!{>35!{>4D!{>5r!{>1!#8t2!{>%a!{>&`!{>&?!{>3!{5$1OQ4CQ4F!{>~8!{>~!{>0!y4$9!{>6D!{>~!{>THp+02Gp+02Fp+02Ep!{H0!#7t,!{>&;!y3,:!{>%!sm$9!{>/7!{>6AO2S4u!{>-!t%,!#A,1A!{>,<O2S4vp!#AB+!{K$!#Iq3p!#P|+Q4t!#QM-!{>&j!{>39!{>4H!{>5u!{>1!#8t2!{>%e!{>&d!{>&C!{>3!{5$1OQ4DQ4E!{>~<!{>~!{>0!y4$=!{>6H!{>~!{>TLp+02Kp+02Jp+02Ip!{H0!#7t,!{>&?!y3,>!{>%w!u^%!{>-;!{>6EO2S4x!{>-!t%,!#A,1E!{>,@O2S4yp!#AB+!{K%!#Iq2p!#P|+Q4w!#QM-!{>&n!{>3=!{>4L!{>5x!{>1!#8t2!{>%i!{>&h!{>&G!{>3DQ4Eg03jM!uJ&HO!$T]'Q!v=,HO2S4zO2Q1RQ4zg03k@Q1:O1O2O2f^p+0!vx%!wt%!%~sIp!w=$6!wS6IO!$x%&S4{p!#5/&Jp+01XO8g03kiS4|Q1!y%$!y3%!sc%Q4{O2O4g03m=!sE&!ta'!sE$!t95J!t9+O2f0O5!uo%!sZ$O2p,3STKg03n]S4}O1!v7+!&o$,Q4}O1O2S4~Q1P!s>3!$O`/O2g0253S50Q1@!t_<LO2S5!$R]$S5!$Y4%@Q!ud+!w,$Nf0O4i231zpB0123f2Q52g040:S53!s1$1cQS54!x7,51O2S55Q1RQ51!&_y$g041XS56!x6$S57O2S58O2S59!xp%!sT1Q1S!&lp$5:O2S5;!wc$5<g0426S5=Q55Q59!sZ4@f0!&Zh$Q5!t3$>O2S5?O2g042_S5@!s]$5g01M>S5Ap-0Q55O2Q21!s1%Q55O3eO3g01d8S5B!vV$@Q1R!t$/!s4$Q1@g02GGS5CQ1Rf1f0O2S5DO1i241y!sP$4!&\B%5EQ51!s%$AQ1@!v8$Q58Q5?g02GeS5F!t4'!s%/v!t@0!s19v!sS&!s~$g02HKS5G!tj+HnS5HQ1v!tj%O4O2i251m!sc$5i261n!s1$6S5I!vY$w!tn&1wO2S5JQ57Q5>g02IRS5Kg03WlS5L!tp,56Q56!th:5L!ub'6f0O1O!&_D%Q1:Q5:!sA':O2O<S5MOBS5NO<O6f3O4Q5<g01fUS5OQ1wQ2!y;$P!$wT$!th&Q!yx&27!~|%1Q!$NV$!&|B$5R!s/'S!#3Y&!s\$Tg01g=S5Ug01gYS5V!t,%f1O3!#:%$i272Ha!tw$7S5WQ5TQ5U!t9'!ze$X!t$%pB1!sI$YQ!tr%!z^%ZQ!tg+5:!tg+5;!tg,[!s/'\!t&&!tR%5:!tR,!tL']!tL05;O2S5^!tL1_!tL&1{O2S5`!tL,1{!tL+1|!tL,a!s/'b!tL01{!tL5c!tL01|O2S5d!tL1eg01edS5f!#3M+SO2S5g!$SC%!u-%g!s1+23O2S5h!s4'!$Sw+2UO2S5i!sG$!t{'!s+%f2Q5Ag01h=S5jg01hcS5k!x>'O2S5lQ5QeS5mO1S5nQ5af5Q!s3%oQ5[f8!s3&pQ5Rp-0!|k/g00?CS5qg01iDS5rg02QlS5sg02RXS5t!|M%TKS5u!sT%;PS5vQ!s%-g00;oS5wO1O1S5xO1S5yO1S5zO1S5!wW$|Q!sn$Q!si$Q5zO2S5}!s:1yO2S5~!s:1vQ!s{$2S60!s9'wO2S61O3S62O3S63O3O3S64g02U4S65O2Q1WQ5rO!sI$6Q1A!s3$g01j0S67Q1@Q!s+-g01jNS68Q1@f4O2S69f4g01jlS6:Q1@O1O4S6;f4Q!sI%3O2S6<O4f1!sk'!s=$2O2S6=f4Q!s[+O4S6>g01kJS6?!s:$g02C?S6@g01lLS6!#E2$g01m7S6BQ2E!&lR$n6S6Cg0274S6DQ!sL&Q!sG'Q6Cg01khS6E!sB:nVS6F!wv%1QS6!#5S$QO2S6Hg027XS6Ig01odS6J!sA$!uj$KO4g0224S6LO7S6Mg02V@S6N!t27f6O6S6OO7S6PQ2cQ2EO1Q6@!sQ7Q!u89Q!u39Q!u-$Q6HQ6IQ!tl&6O2S6QO4Q!tg%R!saBQ!sa,2RO2S6S!sa&O7S6T!t|D!teLEO2S6U!te+V!t$aKQ6Ig02;^S6W!s7$!w{%!{M$XQ12Q26!{2%Y!t@+Z!t@_g01oAS6[!t:$!s+%UQ6SO3!tH&20O2S6\O3S6]!uk$K!tF+^!tF,!xI][!ul'!u^%fO2S6_O3S6`!t6+a!soB`g02;7S6bQ!vQ&XQ1:O3S6c!x_+O8!s$'g022T!st,CO2S6dg0236S6ef!#6U$Q2:g01XWS6!t]$gQ21!s9$23hf0f2O2Q6fO3dg024T!u+$Qf!wY$hO4S6ii284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1pB012;i2<4__x!#>P$<i2=4__x3!s4$=i2>4__x!#An$>i2?4__p!s^%?S6j!#7m1Q1OQ1p!#4u$k!#EO'!s6%lQ1Pf4f3O2O2S6m!sA&3O2S6nQ1Pf!$o;$S6o!s@$_Q1_f5f6O!$p:$!si%p!#K[,_f5!x$&q!#<K$6qQ!#Eh$!#:P-!s+812;!s+$<!s+$=!s+$>!s+$?S6r!${o%!#;S&XO2S6s!#>t$!#IO<p+02YQ6sf;f<f=fufzO:i2@7__arith!w<$@i2A7__sat14!s7$Ai2B!s7&2!s7$Bi2C!s7&0!s7$Ci2D6!s7$8!s6$Di2E!s6%9!s6$E!sL'F!s]&1!s7$F!st'G!s=&3!s7$G!tD'H4SPR!t0%HO2O6!#Jx+Np+02MQ52O4ffp+02Sp+02Pp+02O!#O8MI!#O87M!#M}'p!#Nq&Np+01\O8g01;0S6t!#LO&O2g043EQ5qQ1[Q2H!yu%!tU&!sy-N!sy'4Q1\O3S6u!t~$!se$4`S6vQ!s8&!s=%3g0466!t3&Q!sL$7QS6w!s8'!s=%3!#VE%GQ2:!#:g$NQS6x!s9%1QO!'/k$4O1Q1Qn010!s#$20000O2!sV$48gS6yp+02H!sV$g049IS6z!$oC$!s>+3Q!s{%!sK%O2!s5&I!#;u%{Q2:Q!s[/J!$oh%OQ1!uF$L!tv&L!tv%f1!tf<S6|O2S6!%'4%1P!sO+!s9%RQ6}Q!$Sa$O2f1!t@,K!t@$S6~Q!#PV/iO2S7!|5$5iQ58O2S71!t%%!s<,!#P'$72Q5=Q70Q71!sB-?O2Q5@!s=$0Q!#OY$70!#OY'!s=$O3eO3Q!#OT<5E!sp$i!#L$&i!#O#&Q!#L#%<O4S73Q72Q5PQ5SQ5WQ5YQ5ZQ5\Q5]Q5_Q5`Q5bQ5cQ5eQ!#G\-\O2S7!$|-$S7!#Ub%Q74O2Q!#GT7^O2S76!sU&7O2S78!#3v-S79Q5nQ5aQ5oQ5[Q!#F|/!#DT$!#DO&!#CQ%1O2S7:Q!#C;%!#=hYg020GS7;Q6H!#:r&7<!#AdZMQ!#Bh93O6S7=O7S7>!#=-`K!#=-6!zb%O2S7?O3S7@!u?&!t0X7?Q6IQ!sj-!sS@@Q6b!tT'VO2S7A!#=l+7O8O8Q6dQ6i!#<\$!#<P$!#<G$!#<?$!#;e$!xS&!|[$f0!|X%7B!#;\+!uP$Cf!|5$D!s=%f2Q1_f2!uq/E!}j4!s9%RQ7E!}j+!#;#9?f0Q1Rp+02X!sQ$!s0$f<p+02<O!#9z$@!#8b$!#9#$!#9D$!#9`$!#9V-!#9K-!#9@-!#98$i2I1e!ui$If0O1g02VdS7FQ6~O1Q!}9M75Q79g049lS7G!|m,]O2S7H!#Qz$7F!$~]&3!vm&IO1S7J!s<&76Q1_g02nLS7KQ23g04:MS7LQ!}U&O2Q77O2O3!vG%g03KQS7M!sE%Q5AQ5jg03V`!#Wj+!~2$NeS7O!#6v$78!w?$!&Mh$O2g02==S7Pg04:jS7!#dY,_O!%$B$S7ReQ7Rf0Q5UQ5Tf6f0f1O2i2J1!#W~$JQ5TQ5d!wu$JS7Sf7!#S'$7TQ5af3!s]&;!s]%!sX-^!sX'Uf<!sX$Q5[f6!sU&@!sU4X!sU'VfA!sU&R!#406!#3~Cg04<HS7W!|L87<O6!#3j]!#3$BbQ!}>-S7X!#3yoHO3S7Y!#3ieY!#3iHY!uF2!#3^F!s_$Bg02<`S7Z!{+%!zU$!#cv$!~m&S7[!#3T1QO2S7\!#3O4\!#3O%\!#3O=f0p+02afEp+02EO3!#3<3Gi2K2z!#Fa$K!#3&,F!s8-!#3H$!#3T$K!#@O+W!#@O%W!tq&]!tq5]!tq&]!tq+ei2L2H!#Fg$Li2M2H!#FH$Mi2N1H!s1$N!s+$!#4qM!v}$6f0O1i2O1bi2P1rn10212O12P01021112I11126!sX$Oi2Q2r!tG%Q!uG,Hf0O2S7^!u<1f0O2Q1q!#Ci$yp!#Ci'!#Cc/I!#D@%{!#D6'J!v4&_!#D6%6~!t7,!%8E%2MQ6|O2S7`!vX5!#4u%7`!vX+!#Mo$p+02N!#D`%!#FH<S7aO2!sT+!#:-'O2i2R3SZ1!y3$R!#DZ-L!#79%b!tt7!#:o,c!ty5c!ty&c!ty,!#EF-!#6T'WO2S7dO2S7e!sV$d!#ES%!&^d%!s<,!#ES%gQ5=Q7eQ7f!sB-!#ES&eQ7e!#ES&e!#ES+eQ7e!#ESE7d!ss$A!}I$d!#ES2>O4S7hQ7g!#ESJ!#Do'i!#EF&6!#EF:`O2S7j!#et5S7k!#E@4!#83B!#A=B!#Aj/!#4JB!yv$f0!x\/lQ7l!tu$!#3Q'ZO!}r%!#?`e!tH$R!#?a+Q7FQ7b!#wI&!z@2!|Z$m!z;5m!z;&m!z;,!x%M7iQ!w<tY!w<[!uX$n!w7~!w7/6f0O1!#5z:f2!tB&O!s+$QQ1Pf1!wQ&I!#3T-g04<l!#5C$!#u@%!sJ$J!#4N$Q7_!#4O;O2S7o!}m$!#4w$7oO3S7peQ7p!#3C8TO2S7qO2S7r!x^$q!#3C%!&'G%!s<,!#3C%tQ5=Q7rQ7s!sB-!#3C&rQ7r!#3C&r!#3C+rQ7r!#3CFq!ss$!#3C$q!#3C2;O4Q7t!#QmS[O2S7u!#rK-7u!#3J1!#Gn%!#3=0!z|U!#C_8!#Bn,7X!#@XF1rQ7[!#?Q4Wp+02;O!#^P$!#KegS7heq_sz!zQ%!'NY&O!#;U+J!zQ,g03BIS7v!zG,!vn$!'c{1!%o=$1O1S7wO1S7xO2S7y!w?%7y!#3O%!%KQ+7!%f],!tL5K!tL,Q!tG+K!#L`%!t$$z!t$&z!t$5z!t$,!$9F}!%DG~!%DG-2Rp+02!%DG52!%DG~!%DGR2\!|~$p+02Zp+02Yp+02Vp+0!$6d$Tp!#df&!%DG%2!%DG+2!%DG$7{!u^%!$9F,!%DG,5!$bY-!st,!$:Z+H!t:$!$99+P!sQ%!$C@$!s=,LO2S7|p!$;-5p!$B9+Q7{!$Bb-!$9C$2>!$9C2!%D=32!%D=45!$bc0!$L|3O!u_$9!$9C$28!$9C%!%DO2!|%%7c!{r,M!{r/}!{r&}!{r5v!#F\+!sV'!|+,g04>P!#ff%!w|%Q1_Q6s!#m[$7~Q!$#50!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%@{O1S80O1S81O1S82O1S83O1S8!,?M$85O1S86!$f%&!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$iS87!s958f;!%re/O!%re%!&%F$OQ!&GbAS89!%ro'7Q89O3S8:eQ8:g02F\S8;!%xc%Zg00]7S8<!&J%/YO2S8!,U4$S8>Q2UQ88O1S8?O2S8@O2!sc'Q8<Q8>!tU$}O1S8AO2S8BO2!%rQ,P!%rQ/P!s=&5CQ1P!&l$%!&R`$!&md&8C!%bt'Z!uw%!s1$O2Q8@Q8BQ!&me78<Q!&meC!sJ$Q!&me&Q!&m`&Q5HQ8<!&m[+!sT$5!%w}$Q8>Q8>!sW&8>O2Q8?Q8AQ5KQ1!&TZ,2UQ2U!tO;0!se&2U!&mA-S8DQ88!sr$!t'%!vX$EO<S8FOBO<!%w]/8=O2S8GQ1RQ8=!%wP$8!&yL%!s<,!%wP$8IQ5=Q8GQ8H!sB-!%wP%8GQ8G!%wP%8G!%wP'!s=$!%wPE8=!ss$!t~%=!%wP2@O4Q8IQ5f!%hJ+Q!%hz,8J!%w4-8J!%w42!sZ'S!%h~1!%wF2!%xWQaO2S8K!tI0K!&+{:cO2S8L!%xdG!&ZI25qQ5rQ5s!&id&!&im1!uw$MQ62O3S8NO3S8OQ!&iQ18P!&L$+!&iL-;f2Q!&hq&!&i9'8Q!&L@C!&f&b!-^/%2S8R!&Lb&8SQ6OO7!&?{C!&eqa!&cP-K!&cP%\O3S8TQ6IQ!t]-U!t6,!&ehF0nS8V!t&,8RQ6_O3S8W!&Kc%!}9%XO3!&?,&8!&KcI<!s+$=!s+$>!s+$?!&`Y57Cf4O2Q!&`;%_Q1_f!&_p$8Y!&_|$3O2S8Z!&`L$8<Q1_f!,tD$S8[!tj$!&_s9!&_g=!&_d1!sr$\!&_dBQ8\p+02gf<f!+&v$O8!&#ddi2T!&^|%5!s7$T!s+$H!&MN%S!-,b$!&^w'!%tA%8<Q7~Q8?!',W$4?jS8]Q1AQ1>O1S8^Q8^g04@DS8_!s^&[Q8@Q5qg04A\S8`g04C3S8aQ88!&>t$WQ8`!|{%bO4i2U4junk!ww$!++}%!tR-!%zp$Q8@O4Q8]Q!t=$Q!t8+\Q!#;w1ZO2S8!'nT$S8d!u'$Q8bO4!t+'!&#v}QO1!&#v~!&#v+Wp+02R!&#v5]!&#v~!&#vRap+02`p+02_p+02^p!&$,4Xp!&GV,T!%}n+S!#<1$e!u^%!&#v,!,na&8d!%~]$!sl,!'2\$p+02M!t2$!&#W+UO2S8fp!'5G,!s@'Q!sk%!&$Q1!&$?-Q8!'kk$!&$:%!&#n%C!&#n2R!&#n3a!&#n38!'t'0!'EY3!&#n$>!&#n%=!&#n%\!':32!{}'!sj$!{d'7!'EM$!}Y&!|56_!sO'H!sO,!{}1!sZ5`!sZ'!+Y?$S8g!s]3!|Z~U!|Z~!|Z0!zP$V!|Z6a!|Z~!|ZT!{p$!y#$cp+0!y9%!|d,!xz%!uD$!|Z&X!zZ,W!|Z%h!u^%!|Z-!,je&8g!{I%!sl,!&2E$p!&mR&^!|@,!+=i$!&pI&!|d%!}',!'Eh,!t&'!'lz$!|l&!|M&G!|M3V!|M4e!|M476!|M1!'Fh2!|M%B!|M&A!|M&`!|M2!{F/b!{F'j!{z2!#OT/X!#OT/X!#OTDi!#OT'@Q8iO3S8jeQ8j!&CE8bO2S8kO2S8lQ1RQ8k!#Js%!&IH%!s<,!#Js%nQ5=Q8lQ8m!sB-!#Js&lQ8l!#Js&l!#Js+lQ8l!#JsFk!ss$!#Js$k!#Js2IO4Q8n!#Js/Z!#Js-o!#IP/o!#Js:\!sM$S8p!#JvkjO2S8q!tL0qO2S8r!#Jy8lO2S8s!#JyG!vG$!&L]Y!&lc2!/,_4!-pg'7!#Vd$t!#Vu2uO2S8vO3S8wQ7;Q!#GX%`Q!#G?,!#G9@S8xQ!&kp&!&Mb$!sz%y!#FS%0!#7}%z!#FS$3!#FA$S8{f0!vN,oO2S8|!&N&k!#EE%!s+$S!ti+Q8K!tj$!}G&8K!}G&!te$g01Y7S8}Q!#V\%_Q8k!sF,!s<$!~0'ef0Q5qQ8`Q!#EB$3!#EB-!#:S%3f1!sj&!v+%~f0O6!si,dQ8~!sj02!sj1Q!tW0L!tW1!#=3'f!t\&!tB+7!sU&!tB$90f1!'$,-!#8'$Q90O4g01<F!#<Bz[!#<B~!#<B-a!~I$!#<B1S91p+02g!#<E~!#<ERkp+02jp+02ip+02hp!#<Y9a!#4m%^!#:R+]O2S92O2S93!ud%MS94!#AG1!uh'94O6S95!#<i+!+%D'!#L#,dO2S9!#BI%97O2S98!tS1!#GX,!sV$!#=++_O2S99p!&H~'!s@,[O2S9!s0$!&I6,p!#=o&!#Gt&93O2S9;p!#Gm'!#=?%M!#=?2!-HU$9<!#=B/kO1O2S9=!#=E/9!#=E&S9>!#=H%!']F2OOS9?p!#>V$!uW$G!#=K%f!#=K+g01?4S9@Q1JQ95Q!sVBg01GaS9AQ1HQ1S!/$N,!/$i43Q!#6p&S9B!s,%C!#6~/9Dg01HDS9EQ1HQ9DO2O3S9Fg01`1S9Gg01]fS9HQ9AQ1FQ1SQ2WO1S9IQ9E!s7&!s~$2O3!sI'w!sA'w!sr%J!s?$2Q13Q2RO1S9KO1S9LQ1QQ9EQ!s/$!sO%MO4S9!&h}$5O1S9OQ2Ng01JUS9PQ1;Q!s+@g01KB!/&]$9Qg01KoS9RQ1!x[$IO2Q9QO4Q!s8+RO2S9S!s;2WO2S9T!s{'Q!s?%Q9<!sd&!sQ/cO2S9U!tT1!sW+8O2S9V!t'2UO2S9W!sR32]!t'&S9X!t01ZO2S9Y!ud7Q!sK,P!sd+Z!tK'9O2S9[!t64X!sP+\!t4/YO2S9]!u>92T!sZ+^!sX,TO2S9_!tZ6K!sT+`O4O4O4S9aQ2d!w|=!sb-Q!sb+b!s;,dO2S9c!v|4=!wU6bO2!t&<N!t&+d!si':!sU,!sO-L!sO+e!u5%fQ9V!u/>Q9;!sX+g!sm,VO2S9h!sR4>!sR+i!u0/XO2S9j!u3<M!s\+k!s;,SO2S9l!sT6J!sT+mO4S9n!wN'op!'9^$!#4c$!/5u02aO1S9p!~p+2S9qp!#4S8Q5AQ1<Q1IO1S9r!tE$IQ9FO2S9s!#J'$9rg01MXS9!#8h$!w]$sO3d!'F`$Q2IO2S9uQ!'F[%1O:S9vQ9FO1Q2I!sM&1<Q1Xg01P:S9wQ1@O2S9xO1S9yQ9RQ9xQ2HQ!s?$Q9NQ9OO4O2S9z!tM&yg01PfS9{!s{%9zO3dg01`]S9|Q!/XW%1S3S9}g01T;S9~Q2N!z`=!s+%mQ9l!~'&j!xE3!#9N%!&n7$!zT%S:0Q!zu,!sU0f0O2S:1!ss&hQ!~R3[O2S:!{02b!t8/p!&sH$O2S:3Q!~$%!#3%'^Q9WQ!zy&:4O4!}2C!#5T$S:5!tN,eO2S:6!uZ9!#;J$l!&lg$!}7+!#5Y8p!'CK$!t/&7!u83\!si%k!ty%8!t50!#>h-!t]$9!&_4%S::O2S:!uD;!si0p+02!+\t+2^O2S:<O2S:=!u3+S:>Q!#8:4!tR+:9!#=m%!sU+?O4Q!#6$+dQ9_Q9`O4S:@!|t%p+02IQ!|J%!+[0%2!+[0-2i2V1tpB012Vg01]>S:AQ9HQ98g01VLS:BQ9L!yc$MO3S:CO3S:D!sD$3E2S:EQ1;Q:D!#?_,7!&s9$:FO2S:GQ98Q!sK5!vi$Q98O!'+u$O2Q:Gg01^RS:HQ98Q9L!t=$g01[ZS:I!s{'O6g04DJS:!#qP$!v6&O1S:KQ:F!#A,%1_Q1f!tR&LO2S:Mg04DgS:NQ1@Q:MQ:Fg04ECS:O!sU$!sR$3O4O6O6O5Q!#@z+!#4L%!#3}9Q!#@uA!#Pq-!#Q113Q!/Cf$S:P!#A%-!s9%Q!s95RQ!#A;$:RO2O3S:SQ9GQ!#A1-1cO1S:T!#A1+!sl$!#A1,SQ9KO1S:U!sI-P!sI,9LQ23!#A'%23!t3%VO4S:WQ9O!#48,!#;~-!#9{4g!{T6!-+k$O2S:XO2Q!#9Y$jQ!#8P&p!#8M7DQ!#8E/:Yp!#8E<!#8=':SO2S:Z!#8=&Q!#88$9qO2Q:ZO3dQ!#8,&Q9vQ:S!#8$-!#7h4!un$O4O2S:[!#7h&Q9{!s^%:[!su$!#7^%Q9}Q!#7T:!#6o7:;!#6e2:2Q:4O4S:\!v},:8Q!#3Y1:>Q:1Q!~M'!~<1!vA%!~<8!~7%Q!~2&:Q!~,+:VO3O3S:]Q:X!}X'!-]22!#?x$!x0%!sM$!si$9L!sc$Q:I!xP-6O5Q8}Q1;g03@lQ:Xg01[2S:^!~&$!yy$7x!yy&7x!yy%!-]8%;Q21Q1;f0!tL&7v!tL&!s5%8pO2S:`!#^$%O2S:aO!'[M$OQ5A!z/,!s]+!z%$!sR'bO2Q:Ag03BgS:c!u;$!ux+_O3S:dO3S:eg03CSQ:X!uS$_O3O6!tc%Q:eQ:bQ1;eO3!~y&!#k:|!+r>~!+r>-!#N|$!+r>2S:fp+02!+rA~!+rAR2!t|$!#U{1!#Zz$p!#U{0Q:=!uJ%MS:gO!#>i&!|`D!#4_$!ys$!|hP!#8KQ!/T91!s+'7w!#84-h!#8G4i!s95j!#8Z&j!|R%kQ9GQ:c!#87%!#8R/i!#8R/!sA0h!sA&:_O4S:l!#84/!vSKa!vS<!#7w2!#II'`O1S:mO1S:n!uJ+2S:o!w&8!#8/2kO2S:p!#8/1:YO2Q:p!#8/3k!#8/Al!#8/'q!#8//kO1Q:q!#8/J!s+0`Q9_!#8%%!#Bm'!#CF0:<!#H]/rQ!#FR+!sU71_Q8\!#E<'sO2S:t!#C{%uQ9T!#Ht3\O2S:v!wt15!#Fb2a!st%w!#Ht$!#IK+^Q9h!#Fy'xO4S:y!#HwB!#KC$S:z!tQ,fO2S:{!uE9!#Hw$m!#Hw1!#;f'Z!tx3!+{/$9d!ta%|Q:t!tV:!#?[3`!#H1+_O2S:}O2S:~!#GZ+;0Q:1!w:?!#H10;1!#L>-:7!#L>&S;2!{\,JQ!{,%I!{,&h!#<s8:cQ:`Q:dO3Q:af0!#;{+4EfS;3Q::!|g%!#;[38<!#:|&sO2!#;f/!#;u1!uy%]!#=L%!#;P+;4!s6%S;5!#<,7!t/,:!t/+:a!sZ'6!#<5&9gS;7!tu&3S;8g04GBS;9!u0'!#<#';8Q;6!#<#~!#<#,]O1!#<#~!#<#+cp+02^!$$;5i!#;|~!#;|Rmp!#<%4gp!#<%5Q:~!uG%M!#;y+!~U-!}'5;0!|<&;4O2Q!|#'!{n%S;:!{qB!#;|<D!s/4!#MI1D!s57DQ19!#;`';;!#;m,;<!s1,=!s1,>!sI,!s9'?!#<>%;?O2O3S;@g03HJS;AQ;7!#h&,4O1S;B!#<0+!sq$!#h&6SQ!tJ$!sr$C!#<i5!tu$!sD$DO4S;E!#Mw0!s+-!#8m-:u!w='5O2!#JU'vQ:x!#YE$!w@,!#<i2DQ!#<Y/;F!w_8!#<Y1;@O2S;G!#<Y2oO2Q;G!#<Y2;@!#<Y@!uY$O4O2S;H!#<Y-!s^$;H!#<YWeQ9W!#<Y%Y!#7n8:}!#<Y-;IQ!#:4+!sU7!#Z|-gO2S;J!#rf$;KO2S;LO2S;M!#8[%NQ:1!#<i3]O2S;O!x-1z!#:o2!,0k$;P!#<i%!#=@'^Q9T!#;-&;Q!#^_D!#?L$S;R!tN,!u&$S!uR9!#<f$n!#<f0!#?`+!#`V3^!sN$:7!t^%TQ;M!tV:!#<f3a!#<f+`O2S;UO2S;V!#<7,W!s[0!#:W7!-YB$S;!/PE$;Y!#:]'ZO2!x&<;J!#=I2[!#@k/Z!#@k&S;\!uM%]!|?%KQ!{x%J!{x&i!#=L8;7Q:sQ;4O3Q;5!#=L/H`g02h8Q:^Q12Q1dO1S;^Q9AQ;^Q!$3k&9E!s4-!~Z%_O2Q:UO2O1Q!#>$4AO2S;`!#=;1;`O2Q:BQ1HQ1:g02j>Q1HQ;^Q9LQ;_Q1^!#t_'5O3S;ag04J<Q;_O1!#=$+aQ;`!#=$~!#=$,!/8#~!/8#'p!#:g&_!#=$5j!#=$~!#=$Rnp!#=,4hp!#=,5Q;V!uG%!#=$+!s+/!#4w-;N!{m0!#CF'!#4]$b!s4'Z!{~%!#9-+;OQ;!|2$cQ2dQ!{pD!#=K3!#=B1!s2%cO1S;!{d$e!#<R4f!#<R&f!{d%gg04KX!#;c6e!#<D%;_O2S;h!#;c/!t~%!s2&!#4E3!#3b';`O2S;iQ!~a'!~P%!u['!#;f2!#;i$mO1S;j!u#,kO2S;l!v,8!#;q2gO2S;m!#;q1;FO2Q;m!#;q3g!#;qAh!#;q'n!#;q/gO1Q;n!#;qWkQ9h!#;q$:!#6>9;U!#;q/oQ!#9?+!sU7!#;q-hO2S;p!#;q%qO2S;rO2S;s!#7'%t!z_:!sK$u!#L3D_!#8Z%vO!#L6+O2S;w!{71!#;L'^O2S;x!y,1R!#:}2!/35$9\!{p%!sR&^Q9j!#;9'y!#<qD!#?d$S;!#RY,!v&$!#RY?o!#<q1!sS':5Q9[Q9Z!tL%|Q;s!tD:!#<_3b!#<_+aO2S;}O2S;!#RG,<!#RG?;p!#;|1<1!#?~/b!#?~&S<!#RG,LQ!|$%K!|$&j!#;y5;aQ;`!#;n'@Q;K!+GE$=aS<3!#9o~0!04C%!#9o~!#9o%ep+02`!#9o5k!#9o~!#9oRop!#9t4!$;q+!#9t,Q;~!uG%MO6S<4!#3`8!~{/!~<4f0Q!}P3;xQ!|\1!{D5<0Q;iQ!z8'!z#%S<5!z&E!#AU$3!yx'XQ1@Q!ys%!u4XQ;q!#4?1f0!#3y'!uL<!twO7vQ;X!$MM$1@!u,%f0!u+,!{y}!,Xm~!,Xm-!y`%!,Xm52!,Xm~!,XmR30p!{~5!$Dq1!{~%!#6c%!,Xm+2bO2S<6O2S<7!ua%!|;$8!#<uEdQ9T!#<u%!#6^'!#<u1!#Qh/<9Q;!#QhKiO2S<!/\7$S<;O2S<<O2S<=!#7|%>!{Q3<;f0!#<19_O2S<?!|E1!#R#3d!#<1,!#<]'^Q9]!#:c&<@!#<1D!#?|$S<A!tK,!u>$B!uf92U!x&$!#<10!~,+:zQ:3Q9b!tL%CQ<=!tD:!sx-<7!sq+Q;i!w+<<:!#;l0!#>v-:5!#>v,<DO4S<E!~o%M!~o&!,\2%2k!#4h9;Q;3Q;r!#OE$!#fs<!x?%F!$tl%S<G!#fA:;u!sJ+HO2!#Qr%!t-%3S<IQ;9!t<'!#O}'<IQ<H!#O}/<8!v\6!zP/!yi81!yi1<?Q<@O4S<JQ2dQ!v6D!#aRB!#a:,!#``,<K!#K43<L!#K4%<LO2O3S<MQ!#`[/!#`8,!sd$2O3Q;CQ;!x+$N!#K8/!u1%!s2&C!ui&<GO2Q<D!#AE&!$My'!#_Y,!#Ji+O2S<O!xv:!#Jf/<MO2S<P!#Jf2lO2Q<P!#Jf2<M!#Jf@<!$?#'<Q!#Jf-!s^$<Q!#JfV:7Q9j!|:&O!|^:6!|2/!}~,!|f:8!0;B$S<R!}=,!yk3Rf2!#4V9`O2S<!#Kn0!#3P&!#4V+e!#4V+!#5&+^Q9Y!#30%O4S<T!#4VB!#7]$S<U!tK,jO2S<V!uP9!#4V$1!#4V1!#Tb'RQ:wQ:5!tJ%W!#Hl,!vJ?p!$V+$!#9|&cO2S<XO2S<Y!#4pG8q!#4p4!#7]&:z!#7]-Z!{<'NQ!zu%M!zu&l!#^V;<<Q;`O3Q<G!#If,<;!#@f~!#@f&a!#@f~!#@f-gp+02b!#@f5m!#@f~!#@fR1!#@k5!$^^6gQ<Y!uG%MO6S<[!#5F,!{s-<!#f&08<f0!#9P%O2Q!y?I!#;-&!+2p%!$mY&`!$n5,<\!$p{'1Q<\O3S<]eS<^Q<]Q!$q{-a!$q{/a!$q{C<_!s~+IQ<_O3S<`eS<aQ<`!$q~8kO2S<bO2S<cQ1RQ<b!$q~$<!/iG%!s<,!$q~$<eQ5=Q<cQ<d!sB-!$q~%<cQ<c!$q~%<cO!$q~&!s=$!$q~E<b!ss$!ut$<b!$q~2RO4S<fQ<eQ5ff!+`]%<gQ6l!$p=-f6!$p/5S<h!$qSR3!t+$!,%j$S<j!t-&<i!%=N935O2S<k!tJ8l!$qV58xQ!$nk/3!w9$m!$nkxi2W6heq_al!s6$WQ!$n{'<:!$n{'<;!$ns%Q!,:$%_Q8q!$lc$<n!#5&~!#5&&b!#5&~!#5&-!~i$c!#5&5n!#5&~!#5&R2!#5/5!$=j6h!#3-%e!#;l+!/nQ$<!sY$cOMO6!#NdEZQ9]!#<=%x!#<=8<X!#@s/V!#=O@Q<b!#@s%p!#@s<pf3!#@s9aO!$Y&0!#?j&!#@p+f!#@p,!#AD'^Q:2!#?J%O4S<q!#@pBj!tf-!#5b'r!uJ9!#@m$2!#@m0!#Cr';zQ;PQ:z!tG%s!s`/f0O2S<t!uH2!w&9o!#@eG<b!#@e3!#Cl';R!#Cl+S<u!#:L&O!#:L%N!#:L%m!#:L5!#Lq%!$h8&!#;Z=<nO2S<v!#;V'S<wp!#;Y>!#LQ9!$-n73Q!0s='1S<x!s,%y!s,%!+C,%S<{!s,%|!#L_&|!#L_$}g04LDg04M0Q!$nc%F!$nS%!s/$!$-6$MO4S<~!#L^%!u0'!v{&!1%C@DQ2_O1S=0!to+=!s'$2O1S=3!s;,4O2S=5!v%'g04M\S=6!v1$g03NiS=7!x6$nQ2U!,9D&=8O1g04N`S=9Q8!$Z|%3S=:!wp,S=;!#MQ0}O2S=<!#MQ1<OO2Q=<!#MQ3}!#MQA~!#MQ&==!#MQ/}O1Q==O3dg04O]Q1!/#+'!uF&1UgS=>!y,$vQ:CO3S=?Q82Q!u=&`Q1:g01UB!zm$=:Q1?Q9}Q1Xg02c=S=@Q1?O2Q2HQ!s1$g02cf!z4'!}w-!|b1!{l&8u!#Bu&!{O-!tZ&!-Wr&9OO2S=AO3!{e'O5f0!%Y['0!#Om%=;O2S=Bg04QA!%$j%lQ<n!%&-,2g03P:S=CQ1>!s4&YS=DQ1>Q5wf:O3O3O2S=E!sY-7Q!sF%82!sF$!%&l-3S=FQ5wQ=EQ=?g04RfS=G!tG98f:!sa/S=HQ!sb%82f7Q6gQ5AQ1A!sD$Q=FO2S=IO!,I7$<!s;%9RQ8`Q=E!vH$5AQ10Q82O2S=Jg04TGQ=?Q<nQ=!$bL&=?!w&-n!$aE$=KO2S=L!xP$!sK4!#ZG%v!$bq+=Lg02]BQ<v!$bn&Q:I!ss'O6Q!$bd':KQ=K!#Rr&_Q8u!sh&S=MQ!$bT$=MQ=KQ:O!#?t$!$bO,g04Uh!s<&8uQ5!,M1&!y&$5O5O;g02e?Q=BO1O;Q!v|1!vb4!$n~%4WBQ=H!s?%O3Q6fO3eQ=IQ21!w%-g04X^!sM-O3eO:!%0V+!t/%FO4g04Z7S=N!sa+!yc-Q!y^'Q!yY+;!yY%!yV9;!yV3O2!s}+8Eg04[NS=O!s9+1_Q8s!v%$f0Q2Ug04\cS=Pf0!#4N$QQ8AO5g04^>!u'&o!#e,/mO2!#D%$=Rf1f2!sQ$_\S=S!#J^+=RO!+hN%Q=R!%?#$!#J@$O1!+Ij'1Q!s|0n!s|+T!sb,T!sb/S=UeQ=Ug04a0!tg%31Q!#6&$1_Q8|!se&V!#65+O1S=Wg04b!0/@'!zm$XO1S=YfQQ7Pg04ck!ss,Vf3!w~$!wK:?!}~'Zg04eLS=[Q=YO1f4!|_6Z!|_-=[Q=Z!t_$:O7Q6tQ1JQ=6!tB&Wg04fb!so$S=\O3O2g04h9!tc&2!vC/30O2S=]!u_&^f4!t{?@!t{'_Q=Yf5!tq6!$a^$=JQ7PO;!za%!te&2!vv&=^!vk/Q=\O3Q=^g04iWS=`!tN%=YO3O4Q!{0-=`f5!s@+!zH/Q!zC1!uM+!xK$a!zP'!z?&!wd%k0Q1_Q<i!#KQ%A!~B$S=beQ=b!#SH2k!#SH,=c!#RH'<Q=cO3S=deQ=d!#SE/l!#SE/l!#SEC=e!s{+TQ=eO3S=feQ=fQ8;!{8-!uO-6O2S=g!wv&h!#=f-i!{K&!sY$=h!zX&j!%nW?8C!sV$Q!u:'!sY$kQ=iQ=j!%n481_!%n4D!sJ$Q!%n471_!%n48S=lQ=hQ=h!sZ&=hO2S=m!uV'!tq$!%n?L8DQ5wQ1QQ=kO<S=n!%mt3!t,%!,Cp&=h!~s$S=p!,YN$=!0tm%!sG0A!#3<,rQ5=Q=oQ=q!sJ0!tP/AO1S=sO2S=t!s]$Q5@!sX$o!#WU%=o!#WU'!s=$!#WU2!wp6=pQ=t!w\`!w'+=mQ8?Q=sQ8FOBQ5;!s%$!ws%!uw$u!#Tb%!s@$O3eS=vO<O6f7O4Q=r!#Zw737O2S=wO2S=xQ1RQ=w!#Zw$=!/K2%!s<,!t0$zO2S={!vf$xQ=y!sE-!#Zz%=xQ=x!vK'x!vK,xQ=x!#ZzE=w!ss$!yc%w!#Zz2^O4Q={Q5ff@!%L>,f@O2S=|!#Z~/B!%L/7!#Z{Q!ys$}!t8-Q=}!#Zx:AO2S=~!tD8!,=\I!,=RE!%p8[8w!%nI&>0Q7=!%p$-!%puE!%nC$w!,/S$>1!%n3'!,:lM!%xo+yO2f1!#5J-1_f1!#5o$>!,-2%>3O2S>4!%mN3?f!/@k+!w@,DO2S>5!sh&6!~P,Q>5f=!,-75!#^i_i2X3HB!,+/$X!%m&&!s+$WQ!#8G74O2S>7!#:S$!#<0+2Q8}!#H/$Q1!uJ'=i!%|g'!%o_$B0126!#:y2l!#:y,>8!#9|'=Q>8O3S>9eQ>9!#:y/m!#:y/m!#:yC>:!s{+UQ>:O3S>;eQ>;!#:y&!uU%_Q=w!w9&<!#:l,>=Q2UQ82O1S>>O2S>?!wQ%!s_+><!xQ&!,C-$6O1S>AO2S>B!#6m%!#6H>>?Q>B!#6Hb>=Q>@!skd<Q><!w,&><O2S>C!#;:-=nOBQ>>Q>A!#;EQ82!sZ$!s~%AO2O<!#86'=u!#;S%!y|$>=!|Q+>@O2S>D!#>mF=kQ>=!wM'!sI-QO1S>EO2!v5i!v&->E!v&$O<f2O4Q>D!#9y0_Q<m!y[&FO2S>G!y>&>F!#=o$>H!#9l$>!0M^%!sG0!#=o,>JQ5=Q>GQ>I!sJ0=sO2S>K!#=_'>GQ>!&,'&>!&,'+!s=$!#=_E>HQ>K!vAdFQ>F!xP'FO2!#=g4!#=J%9O4Q>J!#=J89O2S>LO2S>MQ1RQ>L!#=J$>N!vF&!s<+!v>&O!v>$MQ>N!sB-!#=G%>MQ>M!v3'M!v3,MQ>M!#=GE>L!ss$!uF%L!#=G2`O4Q>OQ5f!#=#%!u?%fB!#<40fD!#pO$>P!#=GX!#<f%!sv&=~!#=::CO2S>Q!#=:G!ue$!#=7TZ!#<FI[!vM$1!%d'%!~H$3Q6IQ!,g,+!,&#FPf0!,d'$>R!{['3!ss$!#96%!#<,+!#sJ-!|y$Sp!-mA$!sz$!#sOpXi2Y4dHa!#;k$Y!#;k5!#99&<k!#;^1S>TQ>>!u6&eg02B_S>UQ1>g04lDQ=XO1O2g04mV!s2%6!um'TQ2UQ!sP$Q=\O2S>VO1S>W!sp&S>XeQ>X!#[q%1_Q=gQ!#\5$!#=$-=iQ:OQ=g!s>/3O4Q=!%e]&=iQ=hO3O1Q2cQ1[O1S>YQ1<!s1$g04no!#3}%!uE-ZQ>WQ<mg050MQ9!yl$!uh$!s1%!%ik$!%YM$S>[O2!t#$@!t/&@O1Q>YO5S>\f3f2g03VES>]!t[&>ZQ>F!,Pl$!#wN'!t=$O2S>^!#6Z%>[O2O3S>_Q1OQ5U!s+&5UO2S>`O2S>aO2f1Q>]Q>_Q>aQ:E!sp-AO2!uG&!#=8$b!s{&!vX%!zr$2S>c!#`4&!#5^%f0!sA$!zd$V!tt%f1O6!wB&>cQ>bQ:O!#8G$Q>A!#`5$Q>]Q5UQ>`Q7P!s2&5UQ7PQ7P!#q[$O4g051b!uJ$ZQ>^Q>\O4eO7g0536Q!w,'!s<$!#Ag130!#Ag-d!#@j'AQ>dO3S>eeQ>e!#Ag-31!#Ag-31!#AgDf!s{+YQ>fO3S>geQ>g!#=C&!{T'!}7+;!#]w&>!#U_->i!x'&j!#Ai2!#Uj$Q!{5-k!#:GAj!sa,>EO2S>l!sK/>WO1S>m!#>,eiQ>l!skdhQ>!#V=&>h!~l,!#>z&Q>WQ>m!sG'!$a?%1@!s=%O3e!#;~/f5O4Q>k!#A^+!wA2<O2S>n!wD&o!wD/p!#KY->o!#h/&>q!#B6Jp!s_&!#A~goQ>o!ui'o!v25O<f7O4Q>q!#B-2!u_+=!yz+rO2S>s!#6#&r!#B8%!#X+$S>!1I&%!sG0!#B8-vQ5=Q>sQ>u!sJ0!#B8$w!#B8+sQ>s!#?'&s!#?'+sQ>s!#B8FtQ>w!vSdrQ>r!vS'r!#B8=>O4Q>v!#B88>O2S>xO2S>yQ1RQ>x!#B8%!02<%!s<,!v>&{!v>$yQ>z!sB-!#B8&yQ>y!v3'y!v3,yQ>y!#B8Fx!ss$!uF%x!#B82eO4Q>{g01e?S>|Q>VO1!uB&!#3-$ffH!#BP-H!#BP1J!#XnfGO2S>!#Xn/>}O2S>~!#B]8IO2S?0!#XqO!s%'!&JQ,!&J/E!#WyJ!&GD'8vO3S?1Q6H!%~x+!&Iqc!&I'+g03L8S?2!#ZslKQ6IQ?1!,aiG!u\%?1Q8X!#E;$8W!,at'Q6O!&Itp>4Q6mQ8Zg03L\S?!,yl%f3!&IZ$8uO2S?4!#:|'?4!#3t$8[O2O2f7O!&InV7Z!&IY>!z<+LO2S?5p+03Mf?fpp+01o!&Iff!s+$Ti2Z4cstr!s4$Z!s+$!#G4%!s+$Yi2[4dHl!#G:$[!s+$!#G8&?!,}1+3:Q1_Q>!&%<%?6!vG,!#]n%!sD%1fO2S?!$YT$7ZO2S?8eQ?8eg054N!-%243:Q?7!-$x&?9!ss&3eg055eQ!s7,S?:eQ?:g0578!sl6;!#9W/:O2S?;!%F{$!t%'<p+03!s'%!sR$_Q?;!uA&=!#<Z,?>Q=\Q?;Q>\f1f[g058TQ?<Q?=!#r5$Q>Af0Q6gO7O:Q6vQ!s~&!#t@%<Q=7Q?>!#t3%O3g059m!#uz%=!s'$Q=7Q>iO1S??Q=\f[O6Q!-'1&3=!sl&=Q!sC$!sg&;I!sE&>!sB%>oQ>pQ=\Q>nQ>\f3fHO:!&,d$!se&>!t2$p!tS&!s['O4!sE&?!#v4%>rQ!#v431?!%+J~!wp$5O!$@r~!$@r+3;p+036!$@r43A!$@r~!$@rREp+03Dp+03Cp+03B!wh$!x\,p!zs';!#Iw%8!$@r'37O2S?@O2S?A!ua%!%+d8!$<`8U!$>51lO2S?B!s;13!{w$C!$<r9!tU'6O!$<t/!sc+=O2S?D!$>%>1_Q>!-b8$S?EO!$AY:?EfFO2O2S?F!$A\434O2S?G!u[9<!&$<$S?H!sz/p!#]:$O2S?IQ!%~v/33O2S?J!sg'!%~],nO2S?K!t$,:6!t$&L!#Og$!$BCA<r!sU&M!t:,>O2S?N!v79!$BF$EO1!vw8<O2S?O!t23;{!t2&P!uc3!-u:$!u2,!sO'!s}-!wW08u!v<%R!$C5F?AO!$C5F>x!$C53!uF+!t;$!%,L3;!%wp%?T!wM,mO2S?U!t3-c!sJ&V!#T8&S?Wp+02bQ!$?a$aQ2df0!$BaG!$hF=!%Jx4!sb5zO1S?XO1S?!27%%O1O1S?Z!s3/[!s3,!s$9S?\!$CT%?\O2O3S?]g01I7g05<!%`3&!%Jf-!sx$!%Jf8!tH$!sA'2Q2SO1S?^!%4j2!s%%!u%%S?!279-?`Q9EQ?^Q?`!tX%aO4S?b!$D`%!w+'2:Q1;g05=US?c!x}$FQ?RO3S?dQ;l!$E#3DQ!$DP,?eO2S?f!,wI1?g!w~5!$jL1?]O2S?hO!$Cy0=5O2Q?h!$Cy2?]!$Cy@!uI$O4O2S?!&Ny%!$Cy$!s^$?i!&&H$QWS?j!z2$!$jNH?VQ?!#6_%?!%G~9?@!{r/?N!|r?1_Q=!1iO$S?k!#5~<kfG!}o%l!#5~55O2S?m!tt1M!#302!-{7$?n!#5m$!#6U+!#5`,oO2S?oQ!#3C$!#5OC!#9H%S?p!tX,?O2S?q!u`9!#5O$F!#5O0!#9;4<!s}'r!u83!$nD$?T!#516=}!#51's!#51F!#<_$9!#;0+!0R]+!#5EB=}!#5E3!#9N'?PQ?KQ!#90&!$I$$c!,m=$bQ2df1!$k434!|v%Q?d!$IO%=5Q:BQ?!y_%aO3O3!s?,=AO3!|b-101Q?gg01W7!sf$4Q;kQ?eQ9O!~;$a!#Tr%;kO!$=]$@Q?eO2O9O4Q?dQ2:Q5AQ2:f!-E`$Q2:Q!~F&lQ?sO3f0O3Q2:!sA0!zO+1_Q=~!zu$fI!v$$!v=,~!wP&!sh&!$_>~!#>,$1!#EJ~!#EJ+?!|T%!#EJ4E!#EJ~!#EJRIp+03Hp+03G!|}$p!#ET/Ap+03!vU$?!{i&<!{i,;O2S?tO2S?u!ua%!$_AG!#=Z,30O2S?v!#5s%m!|P:!t=':!#>q9AO2S?w!}sA!#Ou+BO2S?!#E?&y!#6?<yfJ!~}%z!#6?58O2S?{!#3<8?K!#4>%|!#4>2=!sw%}!#E?17O2S?~!sg'^Q?SQ?r!#6PHo!t9%@0!st,BO2S@!%C09!#6P$I!#Dy9@O2S@!#5a&?pQ?IQ?H!#6:6?!#DE'@3!#DEGu!#5~G?!#DE=6O2S@4!tj'MQ?CQ?P!#63-f!#5m$f1Q;lQ!#?/2p+02eQ2df4!$`t-i2\2K2pB112\!-7N$!#4e7!yP+!v>$!-_:$fH!#4r0@5!#4r'S@6Q6fO3!#\X&OQ!&CQ&GDS@7!-|c%@8!sK&Rf2!-E`$1000S@9Q5D!tX&@7!sA%S@:!sR$S@;!#bc%@;Q1Rf3f!#b{'g05>BS@!'5G%f1n20!uv'!2[8$00!#f0$!'5Y&!tj%@9!us$5!s+$6f0Q:!wu%zO2S@=!s4&@3O2S@>f1O3S@?Q1RQ@=Q@>O2g02<A!#7T~!~S&!#7T~!#7T,!#5$%!#7T4F!#7T~!#7TRJp!#7Y4!#V/1!#7Y$!#7T%=!#6=+<!}h%!u^&!#7QHPQ?C!}n%!}3+!~:3t!}f/@1!~f?1_Q>Q!#6x$@A!#6x;@AfK!ty%B!#6x59O2S@C!t40!#5T&!#6g+>!t'%\O4Q!#7L+^Q?J!#5#%!#6WD!#:2$S@D!tH,CO2S@E!uP9!#6W$J!#F%1!#:23!#I~%S@FQ?nQ?M!#6[6>Q!#bg$@GO2S@H!#6^F@@!#6^G>Q!#E^4!#9m&?p!#9m-!#6Q$g!%<O%fQ2df5!#68-!${Y%!#3#%BO2Q1@!2r1$!s9%!tA%>6O2S@IO2S@J!#F;%3f0!$$B%@7!#6W$!se$S@K!/5V+?XO1S@LO2S@MO2Q@K!y'$!$:z$!#FJ0S@Ng05>bS@OQ@B!$04$RQ@N!tg'!#7K$!tz%@!$+&$R!tM3!#887EO2S@!2gP$fMO2S@!#|Q$@RQ!ta%R!ta$R!ta6f0!u`>!v%$S!sj&S!sj$S!uM8TQ@OQ@I!uH'!u%>>!#:-%L!xF%S@U!t,&U!t,$U!t,6Q@T!v4,R!v42f0!sf$f0!%1]$!sd2000S@V!t^91_Q>S!zy&WO2S@XO2S@Y!t]&Y!t]$Y!t]6!vN-@QQ53!s+$AQ!$/?-<!$/?,@Z!$-B'MQ@ZO3S@[eQ@[!$/?/=Q!$/?-=!$/?C@!%3B+eQ@\O3S@]eQ@]!#|h%>~Q1RQ>}!#|P$@!1N3%!s<,!#|P$@_Q5=Q>~Q@^!sB-!#|P&~Q>~!#|P&~!#|P+~Q>~!#|PF}!ss$!uY$>}!#|P2nO4Q@_Q5ffP!#|8-P!#|81R!#|8fOO2S@`!#|8-@`O!$?l9QO2S@a!#|5J!s%%Q1@!s%6!'HY2uQ1@!$qj$@bQ64O3S@c!'HK$!sP93O2S@d!s:11O2S@e!s:1!x{$f!s:&8MQ61O3S@gO!/4/$@h!'IW1!#?~$!'IV4!'IJ$f2!/3G/7O2S@i!/3G-S@jO4S@kf!se2!sU$6O2S@lf7!sU/mf3!sD&5O2S@nO4O4!$YAZ!-nq;9O6S@oO7S@p!-c1Z!'%EE!#75$!2v0%2S@qQ7?O3S@r!'J-0@s!stA8RQ6I!-a\+S@t!$%GE!tm@!tg%cO2S@uQ6IQ@r!t&+v!v-[!w/9:O6S@w!-dx]@u!ti+x!t3;;O6S@yO7!v5F!'Pla2VO2S@z!ta+{!saA@z!'QO,xO2S@|!$'s'S@}!x3a!te%S!$/HJZ!'R;lSQ@|!'R;%Q!/6W-!t0,!$ca\!'1m'RO3S@~!$/zG@~Q6bQ!/637!$/tXi2]4__x!#PX$]i2^4__x6!s4$^i2_4__x7!s4$_!$0F$i2`4__p!#=|$`i2a4__p!%5x$a!#8DA1OQ1pf!2BM%1PQ1_f3!#=]&O2SA0f2O2SA1!-l8%VO2SA2O2Q1Pf8!'Sq%!sS,3!sm$f;!sr'!s@%f9O2f!&Lz$!$;i&f9O2SA4Q1Pf9f!0~D%!s>$8O2SA5Q1Pf6!0~&$!$-p$1_f:f;O!/6E$SA6!u#/Q!#C,$f8!#Ld$A7!t'%!sc$RQA8!#>z%!$2j7!s+A!$30<]!s+$!-uU$_!$3B$!s+$`!s+$af0Q1Rfs!vM$!$1B%K!1_J$!'VT+3TO2SA9!tl$fs!/7<@3U!si%\QA9f<fmfqfrfxfyp!/_z&7O!$3L$!%HSq!s+$WO2!#GI1@Q!#EH%!wA$@Q!#FA41!#F>;@P!#F>$A!#oa$A;!sq%A;Q8<QA;!#F;7!#Go&Y!zo$!tW-!#Hn%!#qa$fOO2SA<!sv$SA=QA<!sy$<!tl7@V!#G9-WQ53!s+$AQ!#G9-=!#G9,A>!#F<'NQA>O3SA?eQA?!#G9/>!#G9/>!#G9CA@!s{+fQA@O3SAAeQAA!$D{8HO2SABO2SAC!{?$B!#GQ$A!1M|%!s<,!#GQ$AEQ5=QACQAD!sB-!#GQ%ACQAC!#GQ%AC!#GQ'!s=$!#GQEAB!ss$!uq$AB!#GQ2oO4QAEQ5ffQ!#GQ-Q!#GQ1S!#GQfPO2SAF!#GQ-AFO2SAG!#GT8RO2SAH!$DcW!/Ra+Q6>!#D?CP!$Cxd!/L~E!#<BD!/K0C>0!#D'Aw!#:z;!$Cjh6kQ6mQ6nQ6oQ!/GB3!#31$I!#7q%I!#7qJ!'fYK3UO2SAJ!s~$!#7%AVQAJf<fyfzp!/ou&8O:!uh$!#6t~!#6t+!#5C%!0}9$SAKfNO2SAL!#6>%LQ8<QAL!#71?@W!#7^%WQ8<Q@W!sS6!#6k$2:QA!#U6$!tN&f!'xT$_QAB!#6j$!}-$M!tB$M!#8M@!sZ$!x6%N!#7B%OQAN!sa$N!tP8!y>$Of0Q6fg05@>SAP!#ku%A=!#l@&QAM!ss$!}t&1RQ!#8H%!#lG'!sH'!sX$!sM&@<!sM+!#8:1>!#8:-Q!#7='OQAQO3SAReQAR!#8:/?!#8:/?!#8:DS!s{+gQASO3SATeQAT!#8:/?!sP$UQ1RQ?0!#8,%V!#8,%!s<+!#8,%WQ5=QAUQAV!sB-!#8,&UQAU!#8,&U!#8,+UQAU!#8,E?0!ss$!ud$?0!#8,2pO4QAWQ5f!#X;%!#8,%R!#8,1T!#6d7OQ1wQ@LO2SAX!/h%+@L!#AR%Q!xC-SAY!s/'Z!/h%/@L!/h%3A[!/h%/!sk,!~S$7SA\!#9PSSO2SA!&e-$SA^!#9S&]O2SA_!#9S/A!$XL6SA`!#9I4f;!/;]$AaQAY!#Hf'p!'{YA}Q8OO3SAb!'{@2Ac!#XhB;O4SAdf1Q6<!#WkE!/bfZ@s!#Rw:7O6SAeO7SAf!t&C!#UOr8O6SAg!u%<xQ@o!#T_G!$w&I!#Oi%!/_+'2Q?X!wk%h!#<$&!#;~bB012`!s+$ai2b4__p!'WT$b!y`<!/]T$A1f!$UQ$f5Q!#N`&9!#N`16O2SAif:!#NH%f!1M?%1RQ8<Q6q!sF%j!|f1!#<kU!#M:-!s+$b!#M@$x!#M@-P!1xR$Pfa!s<&!#=E,YO2SA!'e5$fx!sS%aQAkf?frfvfw!#Ly$=!vm$@i2c!'|%%!/;4$c!#<^,!#=<^ci2d!t#&7!s7$d!s+$!#=S04!#=S$A<!#;P/>!$:o$SAl!#=L%lQ8<QAl!#<w?!+9v$R!#<o%?!'a=$fQO2!#=1'!s=%!t$%m!sx$m!#<GBQ!#<B+O!#<B+m!#<B2N!#<B2m!#<B7N!#<B7?!#<B-n!#;E'PQAnO3SAoeQAo!#<B/@!#<B/@!#<BDp!s{+hQApO3SAqeQAq!#MV8JO2SArO2SAs!uR$r!#<O%!1si%!s<,!#<O%uQ5=QAsQAt!sB-!#<O&sQA!$n`&A!$n`+!s=$!#MVFr!ss$!uq$Ar!#<O2qO4QAuQ5f!#M9%!#<O%S!#<O1U!#<O6AXQAZQA[Q!#;8LA9!#MU/9!#n$:VO2!#MOGQAaQA!#TY$!%-q{!#K\$!#6Z,!%-^D>RQ1RQ>2!#>[2!%-L/ZO2SAv!#IR$!%-L-!#3Bk!s+$!#37>MQAN!|Y5@!|Y/w!{\+QQAwO3SAxeQAx!|Y0A!|Y0A!|YEy!s{+iQAyO3SAzeQAz!|Y9KO2SA{O2SA|!u'${!|Y&!/eq%!s<,!|Y&~!|Y$|QA}!sB-!|Y'|QA|!|Y'|!|Y,|QA|!|YG{!ss$!|Y%{!|Y3rO4QA~Q5f!#Ee%SB!%F^$!3Wf$!|\/V!#CK6B1!|SHA^Q!#Cu6!#=$0!/dT2!#tz>=!+?[/B2O4f2!s7,!$t`_!+<x-6SQ6_O3Q@uO3Q6b!s<,8v!$thL!#BtO4O6SB3!#B%Au!#su/!tQ/!s{95O6SB4!#B8O!#B+&!wh0RQ8<Q8zf1O2Q8!%Vo$f3QA2O2f5!#@r?!#@f%f0Q7Z!yh$!}9$O!#j8+f`!3'x$!|N'XO2SB5f?fqO!#@&$!#V@w!s+$\!s+A!#5<%!s4%N!v4$\!#>,&6Q2I!$AZ3Q@8!s=&Pf1!$@l+SB6Q1P!/`@$!sO':!sO$SB7!#8x%B7Q1Pf2f3!s['g05@Y!$AFC!+QV%!tV&B6!w3$4!s+$0Q@?Q1PQ@>Q@=O2g05A9Q1Jf5Q@G!%nQ%=Y!%t4,B8!%n^/SO3SB9!sF'Q5qQ10g02LTSB!$1r$!$_b,!$_R+SB;fKO2!sW'QB!xA$:!s6-Q8<fK!s;%2O1Q1WQ10!%og%3SB<fB!#8,2:!#8,,B=!#70'KQB=O3SB>eQB>!#8,/;!#8,/;!#8,CB?!s{+cQB?O3SB@eQB@Q8!&Q:$0g03NRSBA!u4%QB;fMO2SBBO1SBCQ!s>$p+03<O1Q!sK'fM!s8%2SBDO1SBEQ5wO2SBFO2SBGO2SBHQ87O3!tF%Q1_g05BYSBIQ1QQBBO2SBJQ1_Q!s7$!sq+K!s9+QBDO2SB!&{,$SB!t^$NO2SBOQB;!#8e%!y+$!u7$O1Q2U!t9%O1!s?$0g05C!&RT$@Q2Uf1!sI$f!wP$!sZ%!z9$3g05CS!%gw%3!z0/SBPQBHQBOQ5F!sx%!%SC-g05D6SBQ!%SK%2U!uX%DVSBRQBCQBJQ5K!sQ$!zy+:!#:]-2U!s:$IQ!40?$!tA'Sg05E9SBTQBBQB!y@'BBO2O<QBGQBN!t\8Q!tW1QBR!wx/K!tYDBSQBTp!$|_+!tE$!w[&O<QBFQBM!tGLEQBL!t@IQBDQBD!u['D!t:$!%k;'BOBOBQ87QB!%g~&B;!sH%!#?z,@PO2SBUQ1RQ@P!#?m$B!#^q%!s<,!#?m$BWQ5=QBUQBV!sB-!#?m%BUQB!#^q&B!#^q+!s=$!#?mE@P!ss$!tt$@P!#?m2lO4QBWg05EfSBXQ1QQ8<fNp!$vr%BYO2!%'>&R!{_$Y!}d'!{p'YO2SBZQBY!/N9'PQBY!~U%!sO&ZQ!/NW$O2!s[&8<fOp!$H7'1@Q!tH$p!$fO$!t>/!s9'!t@-!s9&SB[!s0%!tD+p!#cs+!sU&[!tF2p!$T4$!t?+!#3U%RO2SB\!u_3\!u_3\O2SB]QB\!u_/\!t?0]!u_5QB;!3m'&@QB0Q!#C>f!s%2!xj'!s%1!#`:1!$:]'@b!s/'fQ6!#8H%!$;B6g02SASB^!s1&j!s}$b!$&-&B_Q@dO3SB`!st&!sO$QB_Q@bO3SBa!s=4fO3SBb!tA&SBc!tD9!sW,!$<A%4O2SB!t8$e!u@,Bc!u+;QB!u^78N!u^/!$<n,!$<r<!#F|/4Q@l!#Fg0!$<b1@nf7Q@iO4f3!0IW-!#G5B!%;0P@o!$2EAK!+=4,G!v'$;O2SBf!$6`&SO2SBgO3SB!#QT'!/w0XBhQ6I!0-x+Q@w!#c7F!udRy!$=QC7;!$8O&5O2SBi!uKbi!uK1!tLGH!#yr+!uur!$7wCb!xX&BgQBiO3SBj!$7wHqQ7;Q!sS+!vJ[j!vJ2!#Lm8<O6SBk!$>|]@{!t%;=O6SBl!$?}y[!x~&7?O3SBmQ6IQBg!v}HBg!#P0;!#RpU!{D%9KO2SBn!tT$m!#RZw>O6SBo!vJX!$Dy$Bn!xxB?O6SBp!v/1!wIE6K!+k_,[!z}&6HO3SBqO3O3!{1$fO!#o+2!#o0[]!s+$^!s+$!$?f%!s+$!#oB%!s+$bi2e4__p!$@P$ei2f4__p!$@P$fi2g4__p!$@P$g!#=DM?3Q1Of7!#Lw%0!#>w%6O2SBr!#?V-rQ1QO2!$?>%!s[%:!s[&2f4!sP,f4!#Kb%s!sD'!#@%+!#@u-8<f8f5O2SBt!#NE'4QBt!tB/t!tB%!$@u17O2SBuf>O2SBv!s='_f7!$Ak,Bw!&GQ$Pf:!$B=$Bx!s5+_f8!sP/!#Wz%!0<l'!#r[%;O2fC!tF$!#Nh&f7!sb&_f9!tf$!#BL$;!#lc&!s+J!$A6[!s+$b!s+$e!s+$f!s+$g!#s4$w!#s4-O!2nP$RQB5Q5;!v}+@!wP$!#F^+O!s@+<!s@$SBz!wc+QB;!3Y0$f`fwQB5!s}%@f>f<f=f?fAfBfqfufvO!#Z#$!#ZK$!#fC$!#Ym$!#Z#$!#fyGi2h!#sC%!|@%hi2i3z!0RH%ii2j3H!s3&ji2k2z!|`%ki2l2H!s2%li2m2z!sd%mi2n2H!s2%n!s+$H!%oH12!#U4$5FHQB<O1Q87!&I0,!#Xw$1MQ8`QB8!s/%g05G^QB<QB9O!&HK04g05I8SB{f6Q>6!#YV+!&I2'!#V:'LO2O1SB|!&CE%B|!#Yj+TO3SB}!&IO2SB!+T4,!#Qo$;O1!se'!s6,D!su&B}O3SC0!sm$!tM1fL!sS%2O1SC!sh'C!sa+!sq+!sc$!tT3C!0{?%O!v=&!u^$B~O4!s6+1_Q>6Q2UQ=PQB!2\+$2QC2O4!}l%!sM%7QA:!v=7C!uG'C!v-,UO3SC!tX64!tC+!$5Z$:!tC&C4!tC&!vM2<!vM2<!vM,CQC!sy$5!vM2E!sW'E!v<0<O1Q!sR$!tb2O4!$y?~@p+03=!$y?~!$y?-Cp+03>!$y?5I!$y?~!$y?RMp+03!{6$Kp!$yN&!%1w+!%PW,!#s+'!$y?'?O2O2SC!%Uu$!$y?IMQ?G!$y?%!%OiB>O!%+18EO2SC7!$u^>AK!s_+!s>1L!s>%!$yA$!%L\2!$wC'!%JB%C8!$yE2!$zJ%!%1'/;O2SC9!sd'^Q@4Q@F!$yRHJ!t6&:!st,FO2SC!uL:!$yR$M!%1'9DO2SC<!s`&@DQ?}Q?|!$yN,@X!$y8FC!'0?+!$y8?S!%0p<:O2SC!';2&@0Q?mQ?p!$yE-jQ?fp!'Wf$df8!$yE-f0!#4=%9QAl!#8J>O!#6y$>!#6y&>!#5B+W!#3[7!s}%!u2$AN!#5<%!t->P!t-%?!t-'?!t-,XO3SC@!t14!#6-7?!#6-1?!#6-'C?QC@O3SCA!#9U6P!|l'1SCB!tR'B!#6?/?O1Q!sc$!ub5B{f;!u_$m!u_EQ!t3%!#9'&C!#9',YO3SCD!u_9SCE!ub3@!ub2@!ub,CQCDO3SCF!ss1SCG!uo3!#`g&O1SCH!tb'H!uo0@O1Q!sp$!sr2I!#<D0;QCEQCG!xi+!v0$CE!#;#&G!#<D&I!#<D0!%fD&ArQ8!&0v%!v_;B\O1SCJ!tt'J!vX,ZO3SCK!vX;L!vX3A!vX2A!vX,JQCKO3SCM!ud3N!uO+!u$$CL!uO'N!zH5Q8<fR!#4m&1SCO!u%'O!vw0AO1Q!t7$!u-1!#=#~!#=#$B!#=#~!#=#-Hp+03C!#=#5N!#=#~!#=#R!wq$!{o$!#KB$p!#=64!%7^$!#=#%E!#;x+D!#=#$!s^$C!#=#H@DQ@!%7@%!%an:!t,+C!#8@9JO2SCQ!#9M>1_QA!2w4$SC!'B:<CR!#k#$!#=9,w!#:Q8?~!sg4p!#<+$!#=6&@!+8T,C9QC8!#=%H!%cL%CS!uT,KO2SC!+Wd9!#=%$R!#=%9IO2SC!+ZT3?m!u28!&wl$C:O!%7q5A{!%DD&!#=YFP!#=YGA{!%7k4q!tz4!#C2%!#=f'9Q!%=_&!#=h-o!#=h%nQ2df=!#=h7>!#6W%?5!#6WC!#:8$T!#4[$V!#4[&V!#6^+\O3SCW!#<qHC!#6[1C!#6[+VQC!#>k4!#6U&?!t~&!%7t-M!&3$%!u3EU!u3%X!u3'X!u3,]O3SCY!u3:!t#/!u9+D!u92D!u9,XQCYO3SCZ!sv2!#8R7U!#3%&1SC[!th'[!#8R/DO1Q!ss$!v33!$+z1E!$+z,C!%5J+VQC!wb$]eQC!'Ac/3F!$+z/F!$+zCC^!s{+nQC^O3SC_eQC_!$+z&!,%d&A!3}S$fXO2SC`!#=S&F!$K-$CaQ2U!-dC;!$,^-!se$bO1SCc!$,7$CdO1SCeO1SCfO1SCgO1SChO1SCiO1SCjO1SCkO1SClO1SCmO2SCn!$,\'!tW%Ca!yY-!s%4!#yL$CbO2SC!&<%$SCp!#_-,Cq!s3/r!s3/s!s3/t!s3/u!s3/v!s3/w!s3/!w|$y!$#T-!u-$O1!$%t/!s9+Q1@Q5C!wT&1f0O3SCz!,_~1C{QC`QC`!xc&C`O2QCnQCy!&:AbCaQC!%b,&CaO2QCmQCx!&[jQCl!sZ-!s]'5v!s]+Q7l!u>'|g05J_SC}QCkQCw!s[<C|QC}QCjQCv!sJCiQCu!sJChQCt!sJCgQCs!sJCfQCr!sJCeQCq!sJCdQCp!$0YJCcQCo!$0YICbQC!&yr&Cb!$0Y2<!s$4!&t}+AGQ1RQAF!$0M$C!338%!s<,!$0M$D0Q5=QAGQC~!sB-!$I<&GQA!&]c&A!&]c+!s=$!$I<FF!ss$!u2$AF!$0M2wO4QD0!$,e/YO2SD1!#kn1D1!$,e1D1O2SD2QD1!#6t$OQ1PQD1!$,e-D2!$,e8ZO2SD!s[$@Q5ff[!$T8-[!$JZ1]!$Rv7!$T+Iv!$T+/vO!$T+9\O2SD4!$T/G!#pW;!$+t;|O3SD5Q61!$++3SD6!$+%89!$'o-SD7!$h3%SD8!$'Vp6O!#}AF!#}|%f!%6u$D9!#}O`D9!#}O0Ae!%=2^MQAgO7SD:!#|tv!#|f$!%Bj'Q!%B:G!$&'YIQ!$+l'SD;Q@o!#zFJ@~Q7;!&w_,!%<z-!s+FB!%EN$!s'FO!,gi0!$k1f!s+$!$k%<!#yT$4!#y6'!#3C$1O2SD<!#3z-!&so$f!2#d%OQ7C!%;z05!#?',D=!,FH$Pf3!0[e&!#yG'6O2SD>f!&ul'Q8<Q8[f5O2SD?Q!&FC$!#AQ<f6!#DL/!s0kO2!#yO?!$m#Tp+03V!$ll4_O2SD!',4$Q!#xN1gO2SDAO2!s`$f<fgQD@f=f>!$m<$:O<!xf$!#xH$!#xB4!$`ORm!s+$!#wW<!#Gi&!u0+NO2SD!%%q%!uL$!wW$DB!#Lb'!#GpFV!$Q'$wO2!$QA&!s$-2O!+/B&!t&%@`!t&PWO2O1SDC!t,<!uK$_Q1JfB!,N4-!#LJ$G!#M]1G!#M]+c!#N]+`O3O3SD!#c~2!,MJ&!,Ou&@!2d&$fWO2SDE!,Nm+fAQD!#dI3F!tH2F!tH+D!#eF,_!~y$!#QD3!vM$Cn!uQ,C!&gY$2U!$RP+H!w9+SDF!#O_4Y!sJ%!sE$G!tX&DG!#O_/H!#wp+:QD1!s4+82fa!tf&!v/;C`f1!uu+BQ1_QC`!tl0G!y#,!ti4X!sG%!ti$!#fo&D!#fo0GO1Q!wV$!#QJAH!#QJ,DI!#PM'YQDIO3SDJeQD!0{A/3I!#QJ/I!#QJCDK!s{+qQDKO3SDLeQDL!#QJ+1!,iI&A!2rQ$SDMf[O2SDNp!#^e%DO!|b$N!v?0J!v?&SDPO1SDQO2SDR!#P\'!sY+!$W,-!sr$S!#PF$DTO2SDU!#O6IC{QDOQD!+'+$@QDOO2QDRQDU!#NhbDNQDN!s|'NO2QDQQDT!#NhQDP!sZ$!$V;NJO1QDS!$V;LJ!s'$!$V;+J!#KL4!#K<,_Q1RQA]!#K<$D!%4V&!s<+!#K<%!%4V$_QDV!sB-!#K<&_QA_!#K<&_!#K<+_QA_!#K<F]!ss$!vu$A]!#K<2zO4QDW!$S<+K!$S<4K!#K60!s9&SD!}1$K!#>>+!s5$!#K</XQ!$S<4LO!#K4&^!#K4-^!#K41`!#K4]!#:/']O2SDY!#KA-DY!#KA1D@!#K4PQ!{B/!%432|!#K:3}O3SDZ!%f<$D[!$Pw95}Q62!sB4D[!#Kl3\O!$Ps-!#KKs!$JFD@q!#GA']!$LqC7;!sV,!#KjY@q!#Kj/SD^!tDG!$MbO!%7wD!%7=D!#K2\!vo-_QAg!$FRP@~Q@qO3SD`!#K@+@~!$K:+6H!#JKx!#JB<!#3;$f2O2SDa!#;1%3f2O3SD!53Q&P!1Kl&Dc!sG'!#3++!#JR$5!sQ'QA3f3!&hs$!#J;+5O2SDdf!-Dn'Q1_QD?!%7d$_QD?!$C`%Q!#I$j!#Hz'Y!$Bp&fj!#I+4bO2SDeQ5;O2SDff<!sW$fjQDef=f>f{p+03=O;!w2$!#Ho~!#Ho0!#?6'@!4Bj$!#\@$gp!#CU$!vN$gQDF!#G~0!#?h%!-&3$!#[i$h!#?U/I!#Bn-!#E,'E!#GX0Q8<f[!#;e&1SDi!#B{&i!#B{/J!#Df-!#Ht$[O2!#Dm-c!#Dm?1!u;$h!te%2SDj!#Gq,DQDj!ta3Z!sP&O1SDk!ta'k!ta0I!#FI/3!tZ/b!tZ9!&h+~!#?I%1!$$p~!$$p+!#=[$!$$p5V!$$p~!$$pR!x3$Yp+03Xp+03Wp+03Tp+03Sp!$%60!#Hw%M!$#i+LO2SDlO2SDm!ua%MO6SDn!#}j<!s+$CSQ?w!#zh%!$$0:!t0'KO!$$s8RO2SDo!#|g>DMO!$$h7DNO2SDpO2SDq!$$g&!#~U2!#|K'q!$#g$D!&VB3!sk$sO2SDt!$?$1HO2SDu!sj'^Q!&8j-C!+S7%Dv!#}D$SDw!$%9A@!u8%SDx!t0,SO2SDy!ul9!$%9$!&`f$!vT5QO2SDz!u\4D!t2&{!u\3JO!$$r,QQC9!sO&|!u3%}!$$T3]!$%PMDm!tr+SD~!$%S?]!+gm1E0!uL/GO2SE!&?H3?O!sR&2!&?e,Q!$0,&SE3O4SE4O4SE5!$%o%37!$%o$36Q2dfE!+PFD3!s27!s%$!+z<%!s$+SE!/_u3SE7!&fF%E7O2O3SE8!,Y'0!&f#,!sd$!&fB+!&f]';BO!+'0'E9!+Ph/!yp/D}QDqQ!u^%SE!xH$!2\L'!&fj0=2O1SE!,4V+2SE<!v05!&eB1E8O2SE!+%C&!&eB&?fO2QE=!&eB2E8!&eB@!u=$O4O2SE!%of%!&eB$!s^$E>!+PhVE3!xp$QO4QE!&R`9Dl!|>/!|k,!zO;!,e1$SE?!#3j88<QE?f\O2SE@O2O2SEA!#3q%SEBQ!$6[1!~9'!},,O!sZ%C!#3`$!#4K+^QC<Q!}3&EDO4SEE!$5XB!#6f$SEF!|=,TO2SEG!uR9!#3E$[!#3E0!#6f4?N!s}&!&v33!$Ni$E!+k'$EI!+Q5L3N!#8C+MO2SEJO2SE!$O`+SEL!#3%?!,hD2EMO4Q!#7-'D{Q@EQDvO4SEN!$5@'38Q!{E%7Q2dfF!+Q889HQDp!+0~$EO!s1$EQ1;QE!3`R,DN!#HS$EPO2SEQ!sK91`!z#$pO!+++'EQQ:!t'$!++&,!sq&!++&1EPQDNg05KCSERQDNO1!,g1/DnQ!~4'!}e7!#4oKDQ2!&t:'SES!#4`4T!#4`&T!#4`$U!#4`/!,&F-!sd$!&s|,S!6,R$EV!sI&EV!#4h,W!#4hA!yR/D~QDtQE0!~'%E!$:U+!#5%5DQ!#4y+SEXO2SEY!#4|DUO2SE!,e}2E<O2QE!,e}3EU!#4|A!,e}'E!,e}/!s^$E!,e}?!~:/EIQEA!u}0ELQ:1Q!{K'!{:2Y!{:Gs!{:&\!s1$!zm%\!}H3!{<$]O2SE^!sM8!{<'s!{<-^!{<$s!{<-!ss,!{>3]!sA%ER!s-$!{=+5!+hA,1!,ZC3=!zT2_O2SE`!#Qx%;!&oL%EYQ=AO3SEaQE!,9I~!,9I,3!+gQ$!#Jw~!#Jw%!#a2%!#Jw4W!#Jw~!#JwR[p!#J|4Up!#J|5QEK!uG%MO6SEb!{gKEC!{g2SEc!{j?!,8v6!'':'D!#CL3!#6#7!sD/!,9>3!s$3SEd!s95e!#6B&e!#6B$fg05KdSEg!#6%+1!,Br%!#6I%d!#6I,2Q;dO1SEh!#5=/!tk6!#7u$YO!ti<iQ9EQEhQEi!tV%jO2SEk!,OS5EB!#<[%E`O2SElQED!$N8$EcO4SEm!w7%!}c;!s20DQ!3qH%!t^6nO2SEo!w|5O7SEp!#7H0fO2SEq!#7H2YO2QEq!#7H3f!#7HAk!#7H'r!#7H/fO1QErO3dg05LP!#EB8!v9,aO2!v60!v3%!#49':BQEh!s2$jO3O3SEs!u_7O2!t5,!vv'!sPBEpO2!#G7SDvQ@E!#F4$!#Q`+!#B10EJ!#D0-E!';C1!#B]4!,QD%Et!#G7<tf]!#C#$SEu!#G4'v!#DP2!#F$&!#E%+!6H\$E!,g6%!#Gc+^QC7!#E@'x!$UcC!#Iy%SEy!#G1+UO!,?X9!#G-$\!#G-1!#J5&!#Ue4!$nH$D{!vL%u!tP9!#Fr4!1iV+3N!v:%!v['Ew!w2?!$UA2!#JA'EH!#JA+O4SEz!zH%9!y]&8Q2dfG!#>R5EaQE!,;U$!'42=EvQElQ!w1'!t&+f0!t%>4QEsQEog05MnSE{QEXQEnQEhQEj!#vD%EnO2O5O4O5g01b9SE|!~+$bQEpQE@!%RT$OISE}fGf!%XH&L!$'I1L!#c~4]!#c~0e!#bH$SE~f5O5Q21Q10!'p>%E~O2!sn,O3g05PnQ1JfHf1!s>&M!t>2M!t>5^!t>1f!t>&F0f6O6g05RNSF1!s|'F0O4!sw0N!sw5_!sw1!&\[%Q8^!24y$3!/24%!24y,!s9%!2R;%!sF&!25'&3P!#yB%!2R8/3Q!sX%!#yh'S!zW&S!255$F2!#mB+!#:5%!s9%RQF2!25543TQ!24l+3T!$7T+SF3!#mw'!%y8$!&No'p+03U!$'c0!sf&U!sQ3!$+45O3i2o4SZ1!%1p$o!s+$!25t-3R!uX$SF4!u[7!to-5!u`55!u`&5!u`0F3Q!uD$!z|%!$6s1^O!2Xe$SF6f!s,$7!$,{'9QF7O3SF8eSF9QF8!$/W2V!$/W,F!+3I+gQF:O3SF;eSF<QF;Q54!z|/f8O2SF=!y]&WO!%\W&@Q2UQF=O1SF>!#~m+WO2O3SF?!%]_?BPQF=QF!%a4&F>!|,+WO1QBS!s0'!$'iKW!s'$!$'i+WO2O<O<f:O4SF@QF?!%rP8aO2SFAO2SFB!wM$A!$'|$F!4sC%!s<,!$'|$FDQ5=QFBQFC!sB-!$'|%FBQFB!$'|%FB!$'|'!s=$!$'|EFA!ss$!v-%A!$'|1!/%o$4SFEQFDQ>|!w_&:O2SFFO1SFG!$%W&UQFF!z+%H!$+R+ZO2SFI!$+U2Z!$+U4!sO$J!s0%!$+U/ZQ!$+U,FJ!#xO'SFK!sd,[O2SFLQ!$+[$!4~t$SFM!#xT%m!$+^1o!%tH6FN!$+aSlO2SFO!t;&P!t-&FO!$Q#:nO!%~,6SFQ!+D1m!2Z'D!2YI-!%GHA7;!28~+O!2WDP7BQ7D!wz&!#3x&7E!#|Q3!#|E&!2VP'3hQ1!2VP$3hfEp+03L!2VP/!#{Op!'fG%i2p5LDST!%>d$!2oA$Wi2q5heq_!sh%q!uT$o!s+$!2>X1F4O1!#6|7QO2SFR!#6w4R!#6w%R!#9Y7!{S$F3O2Q!#6F$!#5m$!#3O$!}:%FGQFHQFIQFKQ!{Z%FMQ!z}JFPQ!z-7!z'C!$,6?K!y?$!2QV+!&+fB!#8H$0Q7nO!-pA%!#BB$h!,$F/!xXx!s+$!xO&!s+$!xF5!2?g@xfw!%x/%!2?i&!#:,%!#@0$O1fwO3SFSeQFSg05SbQ1JfKQ1_f4p!&Xk%FT!$#N2a!sA&O1SFU!#Ao%FU!$#N/P!#Ax4a!#Ax0i!$#U6SFVf6O5!5QS%KQFTg05UFQFVO1O4Q50Q8^Q1MQ1!%3c&!t_%bp!#vL$!tC-!s8%!tS4b!tS1j!tS'SFWQ1WQ1>O1!#C\$!tP%MQ1_f6p!#{$%FX!3>j$r1!$iH$rf0QFWg05Vb!uy$!&Sx%!s`$LQ1_f5!tf&QFWO4QE}fMQFX!u&&c!s|&O1SFY!vc'Y!u60R!u65c!u61k!u6,Zf8!#Gp1FZO2QFYO3p,8VLA_OPENQ2;!#^_+SO1O1!#^]~!#^]$Yp+03T!#^]/p+03_!#^[~!#^[R!wT$!y]$!{C$`p+03]p+03\p!#^y0!#DM'!#P9'UO2SF[O2SF!sR$TOMSF]!#u]EFQCQ!#TI,p!''=%F^!#Py9!t>'TO!$&b8!tQ$_!#RD@QD!/Eo%F`O!#Up6f7!#@8$a!$&i&El!#SC8Du!#Tm$F!,~L23!/3D$Fc!#Uv$!$$m+!'\?+3LO2SF!#Ut'Q!#XL&SFeO!%+vFC!'<N%Ff!sy,\O2SFg!um9!#V<$c!$&c9!,~e,!t/+;!t/&h!uS3!%si$!sO,<!sO&i!sz$Fa!u#9!t[/F\!w?,Fc!sJ9!wn%!%CJ;PO2SF!-jH3C7!tZ&kQCTQEyO!#qB,@Q!#`Y$?Q2df!4v],SFlf7g02J7Q1>Q1!3M_$=O1SFm!#6^'f{O1!#6q$f4!#6s/d!v/'1SFn!#4f/S!#4f4d!#4f0l!#4f+oO3SFpO3SFqO4SFrg05W@g05XdSFsQFlO1f7f4QFo!tZ&g05YbSFt!#6f%Nf7f!+B,$Z=!s6&Q!+Gb&f4O2SFuO1O4f5!$=\%0!tr-1!5d4%QFs!}fFyQC!,_x%F!-it9F[!wv/!zM,!xR;Y!}B&vO2SFw!}E78!|[%x!}E:!{h'!z_,!-/+$Fy!}4&!#~i'!}4-MO2SFzQ!zr%!|{E!#4R$SF{!sh,]!#`6@d!|x1!#4B4E1!u`4p!#5/&QFk!s\%x!t^9!vb1p+03!4W|+3!#Eu%!|n+y!wB?!|n3!#4Y'FhQFdQ!#4;&!|P%A!|P&@Q2dfO!#_>,1SF|!%dY$!+cs'!|3/e!uO'1SF}!|30T!|35e!|31m!|3,~!$CZ%6!$E`$!{#$!}f$!z}%!tP%f0O2Q!sQ+3f1Q2U!{T,!|H$[Q!sa%!#X|'F`fdO2SG0!#X0'7QG0O3SG1eSG2QG1!#Xg2T!#Xg,G!#\6'feQG3O3SG4eSG5QG!/AI/!#\&&!#^:%U!#JR$!#\5<SG6!s~+}QG6O3SG7eSG8QG7!#Yg1!w30g!xr&SG9O1SG:!w60V!w6/DA!w//o!#Ea+SG;QG:!#ZT-G;O1SG<!$~Y%G9O2SG=O3SG>!#ZUBG;QG!+e'&G<O2QG:QBSQG9!#ZLJQG9QG!+it&G9O2O<SG?O<f3O4SG@QG>!#M~5!#X@&!v80kp!#;0$!#GG1Z!zB5k!zB1s!v9/AO1SGB!#Y5+GAO1O2SGC!#Y5+[O2SGD!#Y52[!#X^+L!s6%!#Y$/[!#Y$/L!#Y$+GE!#Y$+\O2SG!$Wo$!&5V&np!$]^%GG!%+61GG!#ZO0!s7$SGHQGG!tI,QGG!tG/GHQ!&5V4!~S$!-@/$!#ZJ$p!#Y5$GI!#ZJ%p!#ZJ1r!#Y%6GJ!#ZJSoO2SG!/it$SGL!t-&G!/iw:4!wN$M!tJ8N!#ZMn!#Z',M!+v/Spf1O2Q7C!#YE=k!#YE'!zq$O!+uF/!&Y::!&Y$Lk!s+$!,U#$!#Su%i2s5cst!2zc%s!s+$!#T+/i2t6LRE!#Ye&!3Iq$!&M7-qO2O6QFuf6O6O7Q!+]i'1t!{6$rO2!#N-,3SG!5yp'@Q1ri2u1c!vH$uQFr!#@3'!#O$%qO2SGPQ1!51F'Uf0O1!su&TO!&ts$126SGQ!s_%g05[oSGR!#C?&!sn&pO2SGSO2Q!sN'QBAQFu!sE'!z'$TO2!t7/Q!sk%|!2}N$!tC7!#B-6!sd5QBAf!uF+~!#=7%!st=Fn!sm<!#<#+!,z+%!sl;@f{Q!#ZV&!sk=QF}!sl%f0!,O2'!#;8$!#:_$!#9e$!$t,'!sn+~!sn/VO1QG:O2SGUO2SGVO1SGWf~!#97&g05\FSGX!#3W$f~O2SGYQ!$sr-VO2SGZQG=O2SG[O2SG\!se$!$stIGWQG\!$reQGV!sZ$!&KX8\cQ!$rg'GXg05]C!uk'GY!#:UHf~f~!#:S$!ug%]O<QGUQG[!$t%P!vy$Z!#o>LV!s'$!#o>+V!#;v$^QG:QG=QG?OBOBO<!tl$!tb%!#<09GBQ!#:q&Q8<flp!#:v&_!#9\2_!#9\2_O2SG`QG_!#9\-_!#9\/`!#9\5mp!#;#$O!&H40]O2SGa!#<;2]!#nJ4!sO$b!s0%!#<H/]!tI0b!#<H,c!sd,^O2SGd!tH/1H!$u@31H!tE41HO2SGe!s0%!tE/1H!tE0eQ!$u@31I!ua$g05]ff0Q8!&L--!s6'!sd&X!s6&SGff0!vu-8Y!+,x&1@QGfQ8Y!t2&GXf1Q1_f3!%6&&@Q5ff!5f4$SGg!#=N%t!#=N1v!#<&7!,iwS4!t3$!,iw%G!,iw&G!,iw:45O2SG!,iw7Gl!&Jv_!%C3>!&I%$!tI$mO3SGn!sH'a!$vs+!s8&!&Hl&5~!$wN$G!#GR%SGp!$wW:!t+%6O2!s7&Gm!&Ij+!&Ju%Gq!sc&SGr!sf&!s/+!so+!te+@dQG!6,O$!t>7!u4,e!t,&!t$&s!sP,Gq!s:&t!t<'!s/+sQ!&K-1!s$'!&K6>9f8!&Jp&lf8!%FD,Gu!&KF$!&K]/!sR+i!sR/O4!&Ke-!sQ&3!&Ko+!s\'!'a@$8O2SGv!t:1w!#To%!${/~!${/1!&Kg$!vi$x!&l^,!s=%^O2SGy!&Ib&dO2SGzO3SG{!#px'!#qMDGx!${[`G{Q6I!sl,!tAH{!${XM!&J<t!'d3'G|!uQBxQ7;!sV,!v?Z!'dy$!$~t+G}!&O}w!%%9BGy!%%9I!%$dB!so%!&OH~!&OHJ!{l&4O2SG!%#c%H0!zFHGzQ7;Q!sS+!xHZH0!&UD1!'g6_RQBk!%Oox!'lk$G!'c_&SH1Q!&P0G!{<E!'l3'!u,Z!&Mr_!%SH+!&MW2!tRPD_!&NZ:@O6!%/%KK!#31/SH2!&N40!&N8hi2v4__x8!s4$v!s+$!%RW6B012!3]n$f!s+$g!#@TP!#DE'7Q1_f6f5O2SH!#bV+0f7!#DC,H3f!$=9+0QH3!#DB%!sk%!%0E'8f2!s['Dcf9!sI-!%0r$4!sj+8!&Nl+!&Nb'8!$?j$H4!s^3Q8<f7!to%5!sh,QH5!tp/5Q1!&Ne+!&NQ'Bwf9O2SH6f!0My$f7Q!&N'&C!sI&!#d^%f8O2f!5jI%!$<S%f:O2SH7fF!tC+9f:!&N$Q!$4T6!&N4Fv!#Z_$!s+$!&N:Fp+03o!&Pu$H8!s6%1X!&NM-o!4E0$!s5&1A!sR&9Q!%2p,48O2SH:!%2p$H!#TP%fB!w^$!s3&>!wk&<f>f@f!5Ta%H:!t0,!&NY'CfFp!54H&Vp!4rI%3SO!#[E$!#\h$!3Z5$!#\n4!#\\@hi2w!&Ni%!|k%wi2x3z!3yT%xi2y3H!s3&y!s+$!}E%j!s+$!#]A5!s+$!#]85!s+$t!%4S0!s+$q!#\g+f3O6QGTf0!#]A'QGSg05^H!#x$$FoO!sH$Pg05^gQ!#xI+Fp!s?$>UQ!#]c%g02JSQ!#x~$FmQFqO4O6QGOeQGOeg05_IQFqO1O4p,9gzf_localp!$&=&_p+03^!&ti$!w/$Xp!$&D&Zp!$&S&!+o/'!-1,$gp+02_fQfP!#Z?5!$Gg17O2SH=!#VA+!#l9-H=O1SH>QGZO3SH!$G]CH=QH!$G]&H!$G]+V!$G]'VO1QG^O<f9O4QH!$Fv9`O2SH@O2SHAQ1RQH@!$Fv$HB!}w%!s<,!$Fv$HCQ5=QHAQHB!sB-!$Fv%HAQHA!$Fv%HA!~L$!s1%QHA!$FvEH@!ss$!uG%@!$Fv5HO4QHC!$Fs+9O2SHDO!,0X&2UQHDO1SHEO2!#WL+Y!%LD4Y!#WI4YO2SHF!s0%!#WI/!&yz/HF!#V&+FJQ!#Ti$l!%K',fl!#Tf1n!%K%7!#k3QkO2SHG!t5-QHG!$FT:mO2SH!'l/X!'X}-!'l/~!'l/N!'ke,a!%FEa!'UR4!'ju$1!'|/&4!#;b$I!0RS'!v}&8[!vh1!#:,K!'jj140O2SH!'jjF41QHJf?p!54%&Vp+02SO!u^%!$Bn~!$Bn+!#mX0A!7Hq~!7Hq&p+03_!#6y-OB!%Ep%Fv!wx$vQ!,/M4_f0O4g05`oSHK!ti'!t_$!447L3ZO6SHLO3SHM!,,5$`fP!#k;&g05bD!tG6^QFvO4SHN!,0\$HO!sJ&HNQ!tW]YO6O3SHPO3SHQ!uU%O!#bg$caSHR!uv7QF6O4QHMO3!0VI$OQ7F!#4m+`!,l'$R!%GS%!4@U%H!&@y$1QHR!t{^[O6SHTO3!t1$!tk8aQ1_QH!tC'U!,4$%f2O2f0!tu0b!|}%Rf3Q1_QFA!sX&V!tug^O6O3f4O2Q>]!tC0d!%P|$Rf5!$_</cO2SH!5iQ$SHX!tP,1\f5O2f1Q7PO4i2z2_!3dW$zi2{2H!8C=${!';m$!'C1/!s/&!sF$!'Do$0g05e9QHOQHQO2efRO6!%$i%FwO2SHYQ53QFv!$/,,vfeO2SHZ!#I,-ZO3SH[eQH[!$/&2U!$/&,H!&;h+fQH!zh$]eQH!&;h0V!$/#/VQ!$/#BH!&;h+~QH^O3SH_eQH_!$Rv~pQ5RQ6jQ!4BY&GM!#6GF2QGM!#6G$!#Gb'!0OS%!'z9/!#6L~!#6L42O6!#4{8^QHYO4QHP!#44$_fO!s/$1d!zm$p!$I5'fPQH!7Z2&F6O2SH!6p9%!#AI$!sK$\p!#FM%2m!#yl%9!t7$!~x,0!#O1$!'Z|%!su&HSO2SHb!{]$!+1x%!#7'&6!sf2!&w<&!#{5$!sR&!$Xt-!yy/W!yy0W!yyE!-1~'p+01@QHcO3SHdeSHeQHd!#G}+HD!#Fv%X!#Gs,H!$0g,XO2O3SHf!#GuCDQHE!#ET&E!#Gu'X!#Gu'X!$hTNX!s'$!#x<+X!$hT%;O4SHgQHf!#H\/D!~<$hQ1RQDe!#HO%i!#HO%hQDfO2SHjQ5=QHhQHiQ!sP,!#HG&hQHh!#HG&h!#HG+hQHh!#HGEDe!ss$!uq$De!#HG5JO4SHkQHj!#HJ+;O2SHlO1SHm!#HM,!s7$nO2SHoQGDQGEQ!$5&$5f!#G0%SHp!#GP%n!#GP1p!#sl6Hq!#GSJ!#Fr%SHr!#GI&!,SJ1Q!$3u%!t03s!']-B!s%1!#td:@eO3SHt!%l}2!4aq+~Q!+T1&!#s09!+Tu'@fQ62O!'>g6!#rS1!&9K$!#qH$m!#qS+if5!#q>,Hu!#q<F!#`}<!&4t0!#d'X!'>O+!'0M'_O3SHvQG~O3SHw!#dG`!tM@!&8O$G!+K/HG~!'67/SHx!tcE!+OMb!&7u-K!+N7+SHy!%m</!#f/Z;Q@wO7SHz!sg,!#m`VK!#gk/SH{!#ihFHv!#o^+!#fZo!s+$!'c&7!s%2!#ba&2O2SH|!#eT,!&0[%f3!#Co%}f7O2!%$'&QD=f!+M2$f8!&9X,!+MN$8!$\4$!#PF-8O!4\n%6!sO'f=!s0%1Pf!+Mb%Pf7QA7!#4-2!#PfW!'2{;!#cI'i!%nd34!ux$~!#br$I0fz!+<|AiQH~fMp+043f?fCp!5no&Wp!3uW%3MO?!w}$!#Ax~!#Ax9!#@@%H`O2Q53QF6!#?]/!#>`$!#<T$!#:T$HmQ!#:/1HpQ!#9RIHrQ!#8r6!#Ea'I0!#EYA3QH~!#EY$Wp!5Ye%!0mF$U!#EY~!#EYE!vc&a!vc$f9!vb~!vb:!$2BTdQ@h!'Sy:eQ@c!#;zD!+hw3@l!'S4-!$-V'Gv!#<4-!#<1]!#}7CIQ!+ak'SI1Q@w!#<^a!'T//!#<^$|!'tu$G~O3SI2!t;+3!#<^v!tA%8R!'K}$I4!#|<0I5Q!#<BF!#}8@uQ6IQI4!sz+!4P\Z@y!s@<xQ!'P@c!u9@!+g^$!4xE,I7!#d\e!tA@|!tA$!4wB'I8!y|a]!zx29!#?FC!4TjG!+Rg,SI:!#~Vv!s+$!#~N5SI;!#4?D1OQ6lf!-HW+1Q!+=V$8O2SI<!#>~'A0f9!#>3$9!#>~'Pf9!+>]'=Q!#{{0:O2f!'hU%OQH7!#S]$!'Mu$!#?[$;!+f''A6f<!#?L%4Q1Rf!+cg$!#?<K!#?N`!#|=5SI=!#?]&1R!#{p-ip!6^z%I0!6te$R!#;o2QH~!#;r2!s_$fM!#?Y/Pp!6#A&!#</3!'~=$!#</~!#</=f0fRf^O>!$|f%!#ZA'!#Z<$!#Y|-O7QFt!sM,ep+03bfQQHTQH!$LF$p+03`O7SI>!$}V'!sO+!s'+afQQHbQ1\O7p!5Pl%!sI-a!sw5p+02nf1fSf_O<O3QI>p,8L_c!t/+fp+03cfR!#d}M!8Ge+HUO2SI!-rQ%f;O2SI!#]\$!t\%;p+03Wf0!#\l%!-@R%!t}$!,3#+!#cj+HUfhO2SIA!|j+;QIAO3SIBeSICQI!'~S3X!#cm,ID!s]+iQIDO3SIEeSIFQIE!#\u/Y!#\u/Y!#\uCIG!#\u-BQIGO3SIHeSIIQIH!#\u,l!$hB+!#\u+nQFJO3SIJ!#\kClQHn!#\k&n!#\k'Z!#\k'Z!#\kNZ!s'$!#\k+Z!#\k%=O4SIKQI!-K,9dO2SILO2SIMQ1RQI!-K,%I!-K,%!s<,!#~I$IOQ5=QIMQIN!sB-!#]$%IMQI!-K,&IM!#]$'!s=$!#]$EIL!ss$!v-$IL!#]$5LO4SIPQIO!#]$+=O2SIQO1SIR!#]$+!s7%SO2SITQGaQGcQ!$Ub$GIQ!$i,IGLQ!$h39!#8w8!#En1D5QAb!#En3Q!+:EA<!'r;66!#Zu,IUf6!#F@+!,0^-IV!#F+]I1!&kS$IW!#[:e!#EA'!#A|ZoQHxO7SIX!sgCI!#]9aT!#@[/!sr+H{!#?_m!#WUCOQ6nf6O2SIY!#WK-8[!s;%!7h&$f9!#VI$!#?<$SI[Q1OQBu!s;$!$[X$SI\!#WB-!552'!#W+%5!st%]!#>Vi!#Vx,!%Fs&k!%WP+!7RX$!#W+,4O2SI^!#W+%_f|!#>Q3I!8h8-fOp+045!#>L&Np!6-2%2W!+W&&!#=Z,!#Vz~!#Vz4I@O2SI`Q53f;Q!#:=$!#9d$!#8g$!#6e$!#4P$IRQ!#4'rQI;Q!#BV,T!#BV-k!s8$O2Q!v~$+01T!w'A!w%$!s_$fO!w00!t%$S!w:'1Zp!1/R&W!#BV~!#BVBSIaO6!#?:0f0f<!#?7'!wR~!wR:1!%N'_!,5v/!#3j?SIb!uf+0O2!}Y%SIcf0fO!%N&~!%N&3!{v1I`Q!wY,QHU!tr%Q1_!&R$$XO2!#Cu,!wd~!wd9!#6m5!#=7'8N!#=+A=!$cH6;!#p^`!1h7G!#Z~D!#pB'SId!#<MYI5QAeO7SIe!sg,!#nhEK!'+r$If!#lP/SIg!#;n]!#;b=OQH|f4O2SIh!#Sz-H}f4O2O3SIi!#Sz+5!#;,$SI!$nX$_f!$1n$6q!#R}9!&ZeCf0Q1Pf|!#6]$I_f|QI^!#6%2!$<E~!$<E@!#:%&?!#i}$HU!#5S~!#5S9!#i}'_!#i}A5QI^!#i}$!#9D3!#i}~!#i}CO>!%RH/!#Rp$QI@!#Qv%!&7F%!#QY$VfiO2SIk!#Pz'<QIkO3SIleQIl!#QV2Y!#QV-!-]`'fjQImO3SIneQIn!#QS/Z!#QS/Z!#QSDo!#QS-CQIoO3SIpeQIp!$PF2<O2SIq!#Pe%[!$PF0IqO1SIrQFLO3SIs!#QbBIqQI!+jz&Ir!#Qb'[!#Qb'[!#QbN[!s'$!#Qb+[!#Qb%>O4QIs!#Q_8eO2SItO2SIuQ1RQIt!#Q_%!8/D%!s<,!#Q_%wQ5=QIuQIv!sB-!#Q_&uQIu!#Q_&u!#Q_+uQIu!#Q_Ft!ss$!v'%t!#Q_5MO4QIw!#Q\+>O2SIx!$Q&-IxO1SIyO2QBXp+03^!xf%!$Q&&!s9-!wx%BI!s9,SIz!$P`%!vE+p!%x#%!sS%Iz!s6%!%$-&p+03!%'7%1!%&i,`O2SI{!$RF2`!tB-!sO/|!s0%!$RF/`!tq/I|!$RF'SI}!sd,aO2SI~Q!$2/$!1[{$SJ!+gW&s!$2/1!4zC$SJ1!$1$1J!5N&KH!-xw$SJ!7Bn$QQH!-xz2I!0X,%J4!t335!'C}MD\!#>wD4!s6'9!+H'0O4SJ6!${&~!${&2!#k+$!+A&+O!$qF=M!#U<F!#F<'!#p>]I1!#?q$J!$1yw!53h$!$1y+!&v'0!t69!,a-,!$mu+!'@|jSJ8!yc<!%2F,1Q!5bq$!s7$pQCz!}{$IY!~J&7Ef5!+<4$!#V:%!&&f+4f5!'>plSJ9!$,/'n!#Px,1@!$,<47O2SJ!$i0%J;QH<!sN%J:f>!se$f?fAp!#l=%3R!'>t/!%F=w!s+$!#A}B!#<1&3X!#5x%!1nT$O3p,<gz_room_mon!%L[$Q1_Q7K!%Zj%iO1!9g[03Q1!/g|$J<O1SJ=O2SJ>O2SJ?!sN-8O1SJ@O2SJAO2SJB!tD&!#h\$SJC!,<5%J!29I'<Q1_QD!85x$fjO2SJ!#ie+=QJDO3SJEeQJE!#?i2!1mi-J!$pN+kQJFO3SJGeQJG!#?i/[!#?i/[!#?iCJH!#?i-DQJHO3SJIeQJI!#?i+IQ!#>b%\!#?_,ISQG!tS$!#j;CIQQI!%Z2&IS!#?W'\!#?W'\!#?WN\!s'$!#?W+\!#?W%?O4QJ!#j89fO2SJKO2SJLQ1RQJK!#?W$JM!}1%!s<,!#?W$JNQ5=QJLQJM!sB-!#?W%JLQJL!#?W%JL!#?W'!s=$!#?WEJK!ss$!v'$JK!#?W5NO4QJN!#?W+?O2SJO!#?W-JOO1SJP!$i[-_!$i[4_!#>;4_O2SJ!s0&!#>;/!%CI/JQ!#>;'QI|Q!#>'$r!$i[-r!#>$1!%?c%JRO2SJS!#4Y-!#>$J!%U2%!sy&GM!$I12!%?X%JTO2SJU!t01!#Zn4!,#02!#=D$!#ZpI!,k<$X!#ZpAQ5Tf!%S7$!#Le~!#Le:!#AF&!#4I$V!#LP,XfkO2SJWO2SJX!#34%>QJWO3SJYeSJZQJY!#3k2[!#3k-[O2SJ\!s`&lQJ[O3SJ]eSJ^QJ!$[{0\!#3q/\!#3qD!z=$`!#3t+EQJ_O3SJaeSJbQJa!#3w,x!#3&%]O1O3SJ!'2M%QIyQGbO3SJd!#3zCxQIy!#3z&yO2SJe!sy,!#3}%]!#3}N]!s'$!#3}+]O2O<SJfO<f@O4SJgQJd!#4'8gO2SJhO2SJiQ1RQJh!#4'%jO2SJkQ1OQ!s?,;O2SJlO2SJmQ5=QJiQJj!sE-!#41&iQJi!#41&iO2SJn!#44&iQJi!#44Fh!sv$!#44$!tj$o!#473OO4SJpQJmQ>|p+03o!#42,!s6&O2!#4V+AO2SJqO1SJr!#4Y,!s7$sO2SJt!#M5%a!#M54a!#M54!s9%SJu!#M56a!#4Z+u!s6%!#M5-b!sa&vQ!#M8-c!#5x4c!#5x4cO2SJw!s0%!#5x/c!#5x/wQ!%OY33dO!%NJ&!'i#-f!'h~1f!8+r$SJx!$wD2O!#>q$O2!,Td+!s4$!t}$!~H$!#LI&y!sY'!,Ta,J=!,Ta2!sE&JV!#Dc,7!t5'@O2SJz!t8-@!t8,A!t8,{!s/'|!t;1@!,Uv3J}!,Uv/!#AO$~!tI/SK!${?S49O2SK1!#8i-K1O!%Py9;O2SK!5jm%K!s'$4!w#0!5mD,4!1SL&Q!5m''K2!#DF&3Q7LQK!1Sl'K3O!'>I'Q7M!s@%Q!5lX&K4Q1RQK3!sT'7PQ!5lN,4<!t6&SK5eQK5Q7!7_k%!tJ0p+01G!tL/!s7%!sx&!6z:$!s5%SK6!t[0!s@'!t]+!vB&6!x;%K6!te0p!7>Y$!sn$7eQK7!5n,'9!5lw/7Sf:!5lk%!5mq+>!sI1Uf?!5me3C!sI1VfD!5mY&f9!sI&H!5n02!y9$12JfI!sR%J{f<!sR&M!sR4V!sR&N!sR&y!$=EA!$_F9g05fP!s-%g!$j1$!01U@!s%~!s%1~!&h;8!s$h2Q@fO3!$b68!%Ua@7Q@n!+yl?!#Xp&7!+z=$3!s=4!$-d%i!-7m-!$MiI!s=9!5s^9!#C^@!6>1$!{d$8!%Mj06SK9!#pPHBn!'MD'g05gbSK:Q1@QK8QGxO3QBg!'MI,!#WGB!#[Zm@q!#[Z0@o!%Q#=_!#tLF!%Qp,!#YaD8S!#[;ZR!$RLdBg!x;0!#\mv!%O8$!+sc+@y!$ed\_!x8G!+w_7!$#mE[!zK$!zQ$8R!,dZ/J<!$X[%!s;,HO3SK;!'U:3!$M|o!'URE!s%+7IQ!5zK&SK<!#KG%5!#;^'f7!$e5$!#;E'!#_N'3!#_N$!#_,'!sa&1f!%M4&6nQ1OQD>f!+od+9Q1QO3SK=Q1OQH6f>!sc%A5Q1R!$fq,P!+h&$7Kf8QJ>O2QJ!2c4<!#`9T!-4REPp!7Ev$!#`52PO2SK>!'x7$!uH%T!uH$!#>|%!#th%!#>z$!s3%!s0%K>p+04G!#I8$4WO1fTfBfUfWfXp!6t^&jp+03kO!#QX$@i2|!%IZ$2!#RM$|!s+$w!s+$!5}L$!%J[$d!s8-!#R/$T!s8-!ss%G!s8-!#Rk$!#Rw$KQ1PfD!#`#-4GO1!w8/ei2}2H!2e8$}i2~2H!%J+$~i302H3pB2130i312H2!s2$!5~6%!s+$M!s+$!#bjR!uL%!u^%|i32!u{&!t#$3!&V1$!%L1R!#Tr/!s+$NQFtg05hESK?!$N>3+03^QJBO5Q1Og05ib!sH91_QJ?!$<`+O5g00;6p+03iQ5!6\D&!&,J$>O3O5Q!t9<CO5p,3igb!&Q~X!#c7$O8Q2Kp+03fg05k?SK@Q!8-sBQ2BQE!%-?&>O2SKAp!&P}/c!&A;+^O2SKB!&@o/]!&@o+!2B,$KCO2SK!2$l&HXO2SKEp+03M!2Be$3!9bm/p!#zS%2SKF!&C-/jO1O2SKG!2Be/H!7xT&SKH!2Be$3i!ud$!+Kh$d!%1K1f>Q1_f>!#QP%!#~P$SKI!/Gk'Q1\Q2B!$T+Ig00X@SKJ!:M]$f0O3O!,'w$PSKKQ2!84Y$Q1?Q1!-Cf$<Q1Bp-0Q!sX+3O3SKL!9d\~!9d\'3f!z0$c!tK,4O3SKMOBQ5Ui331gn1!:M`&21013300!{N%l\SKN!z`7cQKLQIzO6!uS$!9J13QKLO4SK!5pC$!:dhAQKLf2O7SKP!vG'!#<I$p-0g00]TSKQ!vQ/RQ!/k=%;f!6|J%fC!$x{$lQ1Jf2fC!92C+0!xp$@Q1QQ1W!s{$O3O3O1SKSO!%_^&;f0Q=XO3SKTi342bs!v&2400g05n9SKUQ1Jf1fBQIzO!1gV%O2O2i353a0'pB0135i362m!s2%6i372s!s2%!,1t$PO!8NW~!8NWR3j!|?+hp+03gp!$^s&!&\O2QKCp!}O$M!&Q1DFbQDz!&MI,p!&/D$!&LK2KF!&V'5!2CW:QKE!&Q#0KAO2SKV!&[?BF^!s[0BO2SKW!'^r1!+t{,^QDyQF{O!&PyFF!0b613c!uZ6G!uZ6a!uZ5Fz!&Pq7ZO2SK!tm-Q!&U&&!sw$K!2E{?KD!vO'K!2KD3KH!te6W!te6d!sh%DoQFfO!&Pn,G!&Pn%FQ2dfU!&Pn+p!,$9&!%_^%>!u<$QJXQJYQJ\QJ]QJ`!#h%%JcQ!#g^J!#gS/GbQ!#fe&!#fb%JkQ!#ev1Jl!#en+Jn!#eTH!#eI%;!+-z9!6~EH!6}X+!6}M$:Q5MOB!#fA,!#f>$!#ez%@O2SKYO1SKZ!#ez+KY!#;/$[QI{QI}Q!$1W$J0Q!$0w2!#`3-!#`K,J3QJ5f2Q5l!#[V$5!s0&af8!s0&!$M9C!#U=9!6HI_g05oZQ1@!#Lv/1zO1O3SK\O2!$N71!$0BDK\!#Rr+!#M7$!6js$6gQ6h!%hl%!&uy91r!#`+$g060=Q1|O1!%S],|!#Jq/!&v='np!&og$!sr$!#sk~!#sk9p+02ff0QE`Q!#Bn2!'pH+Vp!#=/$B!s%$AQK!sA$!'pY2p+03OQKDQ!#Be2KFQ!#B>$!#B''!+s-2p!,1H'!#B?$!#BK$p+03df4Q!#t}$!#tI$!#sI$!#q>$!#nu$KZQK[!#n4%`!#n44`!#n44!s9%SK]!#n46!$;T+K!$qe%!#Pm$JuQ!#n#-b!#n#4b!#n#4bO2SK^!s0%!#n#/b!td/K^!#n#+JwQ!#mu$!66{-f!66z1fw!#]y%_O!%gYWI!+5o-QI^!#k3:6O2SK!+5~$SKaO!%gOAQJ8Q!$3J+40!$3J-B!#R;'K1!#R-$!$3:$BQK1f>!sU$!$3:&!ym$T!$3:~!$3:VZQKIO!/+;%p!$0B$!8V;$60ZSKb!%c|~!%c|'!&w;+h!9kg&!zp&OC!#F:'!#F8%@O2SKcQK!:%{%!sA-p!&\5%Kdg028?SKep!$1j'!uG$27SKf!uG,2Cl!#Cc/k!tO'Kcf@f0O:!#HVC!u2+hO7!#FZ&pB0123Q>]Q!v[~!v[/!vV$_p+03gfV!v$,_O2SKg!v^5?O2SKhQKhO3SKi!va6[O2SKjQ!v\%[!#9f$kQ1OQ!vZ?j!tN'Khf?!s_%:SKl!v`H!u7$gO7SKmO2SKnO2SKo!%c5$!%k<~!%k<,gfV!vc+`OB!v0&KgQKgO3f!2`^$;QKgO2O4!xH$iQKo!s<'h!ty%KkQKnQ8}!s:$jQ!1N:&QKd!&W#'!1Mt&KjO2!v~,g029Xp!$PT+!$;u%I!/v7$flO2SK!-?n+?QKpO3SKqeSKrQKq!$/32!3&/$!$/3$Ks!s]+mQKsO3SKteSKuQKt!$/0/]!$/0/!&Pc%!$/0=Kv!s~'!#x]$KvO3SKweSKxQKw!$/,+JO!#E]%^!$;~,JPQGdO3SKy!#FJBJOQJ!,v1&!$8=$!ss'!$/#%^!$/#N^!s'$!$/#+^!$;~%AO4SKzQKy!$-|8hO2SK{O2SK|Q1RQK!-:$%K!-:$%!s<,!$<%$K~Q5=QK|QK}!sB-!$-v%K|QK!-:$&K!-:$+!s=$!$-sEK{!ss$!v-$K{!$<%5PO4SL0QK~QJrQJt!#=j+aO2SL1!#=m2!$,]+I~p!$,]&!#=`+!$-T/I~!#=`'SL2QK^Q1@QGgQ!&SIIGjQ!&RO6Q!#G~bI:!-BxF!#F=$!6f}&!%8}1!#F/'op!'%#$!sd$!%KZ~!%KZ>>]QKlQKmQ>]!wo%f?!wZ&RQ1_!#6Y&!-E:$SL3!9WC1!#7,%!#7',5SL!3CE,!8zg+!'%y&0O2O1SL5p+03\O3Q!'XD$Wf@!1+<+34SL6O2SL7O2SL8O2Q!#4#$!#3N$!~Q%!|O%!z:/L1Q!y>m!%-&J!&Wv+|QAb!#~iK!#~$%6!%-59!#~y-6Q!%,uH!%,VD!%KDD!%+eg!%G[CI!#~zI!&Lz$!$X{+8!%,1~!%,11!%,#'1QIZO3QI[QI\QDdQ1!%+V&6f!z\$9!%+Y$!-\I%!+ou$!#u>o!%+]5o!#n{+p!9:F$QH;!s0$!%Cv4:!$mk19fS!$q>&Rp!8'?&!3R7$O>!vc$!$qM~!$qM:>]QL3QL8!~GZ!-UyU!&dR%!#<k%Gk!#Nv1J!-@N$SL:!#NiC!-iq,!yY0!0B1,!$c6D!$`t<6OO7SL;!~;fe!sHD8!}OIIf!-WQ1O!$zfvIhQIiQIjQ1Pf5!-f;'HI!-f1B!$zAHp!9MR$!#SP&!0``%!s;$K2p+042fVfB!&I@$Up+02Y!$vs/!,py:!|3S!#|%-!|?S4QL7f3g063XSL<Q8^QL6f<!&~m+Ir!#=$$!#<R&Vf?f<O4!#<;~!#<;>!#6g5!$>n2f!%CH+!%x;15~O3!&l[&L=!&m@:|Q63!sB=Go!sB4L=!%cD3!&kq6!$n[45!#=I2!%D>,!$nm2!$njp!&fTB!&al%WO2SL>!&f_IG}!szA!so%!&dBOJ!%1%fL>!$9[`I5!%H&$L?!sgZ8SQ@oO7SL@!sg+!&^9-!#?m]!$7OH!&\2-1!#Sa'4f!,>;,f!,>:-!-+,$!$b$%!%FR'f6!%^e+3f6O2!%^i$OQDd!$7H,5f6!&[%E!#@CB!$6O2H8QH9QH;f<p!&Y$-!#J-+PO2O1f=f?f@!#?{&3S!%EC~!%EC@f=!#vD&!#vF$C!s3'!#ig%!$lO$f0!-]|%N!%AN%!'Qc$Pp+03eQ8<f!%tQ3!#`7,!#kJF!#s_A!#6~9J3Q!$|u?!yu3!%SB5ZQ8O!#L3HIU!$Ki8!#5x%3Q!%Ru_6R!$ykG!#3K?!&/-46Q!%qN+!#3aI!#M&D!u8:@w!$EPD!%Ra,!ubb!&-:$!7iH'!#MxI!&,:$V!vK&@qO3SLA!#N-3!#N+kB!$ElCOQ6lf!'N'+2QAj!#N<$1Of;QI]!#I$%!%Sp%7O2!#N=,Pf5Q8<!#NW$!#NCE!#N=O!#4~'4~!#NF+n!#NF0@O2QJ;p!$}U%!$2?/!~j1fRp+048!#NF&Qp!8RZ%2Z!#NA~!#NAA!%@h$KAO2SLBQ53f>!#4W~!#4W8!%Sk1W!%Sk-n!s8$!w%,!s5$!#RN3J!#RN28!sb$fR!w30!&ZA'!8Vq$]!&00&2Z!%Sn~!%SnCLC!%Sn'>Q1!'D^'2f!0|Q%1Q!'DF'7Gf>!$c[0!,hR$!$cX&f?!$cU+!s2+!$cO,!s:&Q7N!#hP+22!1I+%SLD!#M,$L!12V$!|['g0642SLE!1IS'R!7T_%2SL!&TT$!s7$22fA!sn&G!}f%L!'R6$!sn/YSLH!sM&Q7!1`#$@Q7L!145'Q!t{'g065?SLI!s@'!sS+22f!:j3$fC!uO,L!s:&Q1@Q>P!sz$G!$|9&!vH+s!vH0s!vH-s!vH6s!vH/JSQ1RQJ!/u&0QLE!$}$%Q!u~/J1!ut%J1!ut0QLH!$#x&!uo/v!uo3QLI!s;'!sN+K_fw!uc/w!uc+Jx!uc%!$}o'!$k/'H~!$k//!%=9%!uf$!s3,!$k7-!s;&!uh'U!uh$T!uh3!$~a&!ui1!0n9%J4!ui3!$%_'!uj-!#Y{+!uk/!s<+!ul,aQK`!um-Q!$&#%Q1@QL:Q1@!1^r$5jQ!8-4$!uV&7NeSLJO!+,2$!;wb%!sA%f=Q!s?'!$W#&!s?&E!s?+=|Q1R!{P&O!+<}0K!+<s$p!9}6%L!,Cp+VQLKO3SLLeQLL!#v#1!9f+&7xO2SLM!#u#-EQLMO3SLNeQLN!#v#-44!#v#-44!#v#CLO!s~/]QLOO3SLPeQLP!%Kg2VO2SL!%3-%45!%Kg0LQO1SLR!$0L'45O2O3SLS!#v@BLQQL!/O|&LR!#v@&45!#v@&!s0$!#v@J45!s'$!#v@'!tT$<O<fXO4QLS!#v=74?O2SLTO2SL!zw$LT!#v=$L!,Bk%!s<,!#v=$LWQ5=QLUQLV!sB-!#v=%LUQL!-pP&L!-pP+!s=$!#v=ELT!ss$!v'%T!#v=5gO4QLW!$>l+XO2SLX!%3@-LXO1SLY!%3@,48!$5E34!&/D'!ww,!uj$Z!s0%!|9$!#vc%48!#vc-L!-pq2p!$xR$!sq$Xp+04!1kP$!$7m-!s9'!t?'!s9,SL!-pH&!w^+p!$xJ&!t=%[!s6%!t?'p+04!-~$&@!#>wFf1!$u~'4!$ue&Q7T!&uq51!#LX8g065eSL\!#\N&!-nE'a!$tb1!&Ug8!#\~'8MO!'Hk0!sy,!-m_'d!t&3!#]m'DZ!sy,60!sn05sQ62Q65O2!vB$!$s9F@jf:!-n#'!sD/8Q1@f9O2f:!#Nf,!s2-!$s_4!s+$Gv!sW;f:!t/6:O2!&BW-!#^<R!#]cE17O2SL]!%{#P!s=9!$s~J@|!$s~'Q!$sy'L>O3Q6Q!$syM!tTbG~!tT6!#`o%YO2O3QBn!t\O!%Q'X!$H[%8!#Q_L!ula!xX%!ul81DQ1!,-&&6K!uqO!t??!$y[%!$u$K!vK@Q!$utf8S!'Fl07<!#{D-O!&B4mi384__x9pB0138i395__x10!s5$9!#Tk%!#6YC!#A3$6!&Z?%!#AT$!%mC$Q!$s_'4!$s_+;O2SL^f5!#EM,!sM+7Q1_QL^f8!sC-!$sk$1Rf!%1l'!sU+;!s|,<!,nK%!s\'!sG%:Q1QO3Q!$s~$A5fAO2QH!%3n/!s+J!$s\NvpB1138!s+$!0WS$!'sW'4FQ1VO2fHfOfVfjfNp+01Xf!%5A,OO2SL_!sQ$fUfCfMfTfDf[p!9'I&np+03jO!#Q;$@p!$p++!$pI$d!#Q5,!$pg5!sV%i3:3z!4XN$3:i3;3H!s3&;i3<3z!89~$3<i3=3H!s3&!#eh$!$prF!$r]$}!s+$ji3>2r!$s%$>i3?2q!$r-$?i3@3H!89v$3@i3A3H!8;2$3!#SK$!'?e$!'?_$li3B2r!s^%Bi3C2q0!s2$!ux%ni3D2H7!s8$Di3E2H6!s2$E!tT-~!s+$Qi3F1!tq$3F!s+$!sm%!$th4NQLBQLCO6p+03@OaQ!<;R,!$la$9~Q!$puRB!$rp$fp!&D1&g!$F?+bO2!$po/!3>E+3`!#>G&!$ov&J!:_K&p+03Q!$U/%P!$pn2!;EQ0p+03!;ET4J!:^u,p+03m!yo$!,ln$h!$pe2BQ1_!$j4$!$pX-!$ol@!$o_~!$o_3gQ!$oR%!$oM7Q!$oH8gQKLQJv!$oH$!$o0$!$n`5Q!$nN6G!$nN/GQ!$n+%KT!$mq4Q!$ml&FQJv!$ml-pB0135!s+$6p!$mY,f2f1f0OR!,+z1!<Bn+Df3Q2J!<@j6f2!$n<~!$n<Rop!$_>&!ys$lp!$nK4!{w%!{_&!31E+3a!{J'`OMf1O!/MH%i3G3ms'pB113G!s+$7f0!}PbE!t6%!tf,j!}P,e!}P2!2hS+3c!}P3!$HP'jO2SL!9]E,3T!}]&S!}]3b!}]341!}]4L!9\9040p+03mf\p+03k!}]3EQ1_fEQJu!}]~!}]`j!}]WjQKL!#v~%e!#Px%a!}jWJ!}j0J!}jHIQLa!}jG!wJ$!$z`$f2O4!}w&8]!w5$;!s/~!s/KGQ1G!s/$IQ1I!s/$?!s%$!vC$9~fCQ2NQ2O!{~,XO2SLbp+04<p+04;fAf@f?p+04!93\+48O2!<G4$f;f:f9f8f7!|?/4!959+46!|?;4=O2SL!9^F,3!93r%3!93r245O2SLd!|B2!93u4L!4h8,f6f5f4f3OOf2g066QQE`O1SLef1Q!16`0!$%\%Nf1O1Q1O!&[E'4CfDf0!%+bI!%&^'!y#,FfEO4SLfO3SLgO6Q!vs%;p+04>!<Hs/!t:$p+04@fDfof0QLb!~?3XQ1_f!%pD%!#aF%SLh!~L+!<__%67iSLiQ1JQ1\fof0!;4p%!~Q'Lg!~Q~!~Q,Ef1p+049!v16GfFO4O3!~hS49QLgQLh!%,i;Lg!ua&!%,fBLgfD!;~u%!#3=0!%,^%QLf!$f,,f!&^r&Y!#3H,1fYQ!%,:/>!%,:$Lj!#3U;0fXQLh!#3U-!#3_16O2i3H3fc!%,%$HO2i3I2F!s4%IO2i3J2t!#3~$JO2i3K2t!#4:$KO2i3L2t4!s4$LO2i3M2t3!s4$MO2i3N2a7!s4$NO2i3O2a!sl%OO2i3P2a!sl%PO2i3Q2a!sl%QO2i3R2a!sl%RO2i3S2a!tw%SO2i3T2a1!s4$TO2i3U2a!#PF$UO2i3V2t!sP%VO2i3W2t!sP%WO2i3X2t!sP%X!,FlU2E!sP$F!s/$!<[{G!z5':f6Q!<[q0f3!#Ad~!#AdQ43p+042p+04!|F$!#>#$p!#An&kp!%1E'!#?s%f!#?/+e!#68&dOMf2!7vn$!#9k~!#9kjE!#9k+2{p+04>p+04=!#9a+?!#9a+:!#9aA!1@4+!#it$k!#9d0LT!#9W,i!#9W%h!#9W27O!#Bp2F!#9T4T!#9T8Q!#9JNEfF!#9J^HfGO4SLlO3SLmO6!v\&=p+04@!#9J3Ep+04BfFfqf0Q2{!#9J2ZQ1_fZ!#9J%!-G6$SLn!#9J0Q!#9E'q!#9E4m!#9E~!#9E'G!#9E$;!v+6IfHO4SLoO3SLp!#9KS;QLmQLn!#9K<m!#9KJmfF!#9K@l!#9K6[O2SLq!#9N,[!#9N&!#9A?ZQLn!#9A@!s-$H!s-&I!s-&!1$c%3K!s-&L!s-&M!s-&N!s-&O!s-&P!s-&Q!s-&RO!#8P'!s-$T!s-&UO!#8>'!s-$WO2!#3~~!#3~@!#4/KF!#4/+Lqp+04?p+04>fB!#4/&@!#4/+;!#4/A!#3M,!1_C$Lr!#Fm7@O2SLs!#4<,j!#4<%!9S~&Lk!#421!;/-4Ls!#42eFfG!#42LLpO6!vB&>p+04A!#3m3Fp+04CfGfrf0QLq!#3m2[Q1_f[!#3m%!4QZ%Lt!#3m:r!#3m4p!#3m~!#3m'H!#3m$<!#3m5JfI!#F4W<QLpQLt!#3g<p!#3gJpfG!#3g@o!#3g6\!#F4/\!#3dG[QLt!#3d~!#3db!#Dh~!#Dh5:!#Dh27!#Dh~!#DhR7p+046p!$/Y&4p!#Dr/!#_l,!#Dh%j!#Dh+i!#43&hOMf6!#Dh~!#DhG!#7VBH!#WL2]O2SLup+04Ap!#S@%!#7`%B!#7`+=!#7`A!1U4+4;O2SL!3p>$!#7`4BO2SLw!#7`,l!#7`%k!#Dv2:O!#Dv2I!#7j4w!#7jeHfI!#Dv^KfJO4SLxO3SLyO6Q!vi%!u9$C!#8/3Hp+04EfIftf0QLu!#8/2]Q1_f]!#8/%!/^d$SLz!#8/:t!#8/4y!#8/~!#8/'J!#8/$>!v+6LfKO4SL{O3SL|!#85S>QLyQL!%^-<Ly!#85JyfI!#85@x!#85035!#8-,^!#8-G]QLz!#8-~!#8-\!#4'~!#4'`I!#4'+35!~n$p+04AfEfA!#3y$C!#3y+>!#3yA!1QY+4<!w>%!#3v5CO2SL}!#3v,m!#3v%!1s^&Lv!#3l1J!#3l4}!#3leIfJ!#DXM|O6!v?&Ap+04D!#3O3Ip+04FfJfuf0Q35!#3O2^Q1_f^QL[!#3B:u!#3B4|!#3B~!#3B'K!#3B$?!#3B5MfL!#DKW?QL|QL[!#3<<|!#3<J|fJ!#3<@{!#DK6_!#DK/_!#3CG!wb$!#3C~!#3CY!#DC~!#DC5>!#DC2;!#DC~!#DCR;p+04:p+049p!$]`%!#DM,!#bK,!$bm+!#DC&m!#3v&lOMf:!#DC~!#DC>!#75BK!#D:2`O2SL~p+04Dp!#QA%C!#7?$!9pf+4@!#7?A!9rC+4>O2SM0!#7B9EO2SM!;>I,3!9q#%3!9q#24=O2SM!#D=2!9q&4M1!#7OeKfL!#D=^NfMO4SM3O3SM4O6Q!vl%Cp+04F!#7l3Kp+04HfLfwf0QL~!#7l2`Q1_f`!#D=%!2xe%M5!#7y:w!#7y3M4!#7y~!#7y'M!#7y$A!v+6OfNO4SM6O3SM7!#8#SAQM4QM5!#8#;M4!#8#IM4fL!#8#?M3!#8#6aO2SM8!#8&,a!#8&G`QM5!#8&~!#8&T!#4#~!#4#WL!#4#+M8p!#k#&DfHfDf!~P$!8k3+4A!#3uA!/tP+4?!w,%!#3r5FO2SM9!#3r+40!#3r%!:@D&M0!#3e1M!#3e49!#3eeLfM!#3eLM7O6!v?&Dp+04G!#3H3Lp+04IfMfxf0QM!2QK2faQ1_fa!#3H%!1cV$SM:!#3H:x!#3H47!#3H~!#3H'N!#3H$B!#3H5PfO!#DCWBQM7QM:!#3B<7!#3BJ7fM!#3B@6!#PY1>!#38,b!#38GaQM:!#38~!#38R!#D4~!#D45B!#D42?!#D4~!#D4R!#o6$p!#xk&<p!#D>/!#ao,!#4>%2!#4>+!&?,&40OMf>!#D4~!#D45!#7&BN!#D'2cO2SM;p+04Gp!#Pl%FfBp+04!;d++4C!#74A!;eU+4AO2SM<O2SM=!#7:7HO2SM>!#7:,2!#7:$41!#D-2!;df34!;df4M>!#7DeNfO!#D'^QfPO4SM?O3SM@O6Q!vl%Fp+04I!#7a3Np+04KfOfzf0QM;!#7a2cQ1_fc!#7a%!0]u$SMA!#7a:z!#7a4@!#7a~!#7a'P!#7a$D!v+6RfQO4SMBO3SMC!#7gSDQM@QMA!#7g<@!#7gJ@fO!#7g@?!#D'6dO2SMD!#7q,d!#7qGcQMA!#7q~!#7qL!#3n~!#3nNO!#Cr,Dp!#i{&GfKfGfC!|%$!#3d+DO2f?!#3d=C!~r,B!vt%!#3^5IO2SME!#3^,3!#3^%!sS'M<!#3T1P!#3T4E!#3TeOfP!#CrMCO6!v?&Gp+04J!#373Op+04LfPf{f0QM!+dO2!<|d$d!#37%!3]I%MF!#37:{!#374C!#37~!#37'Q!#37$E!#375SfR!#CrWEQMCQMF!#31<C!#31JCfP!#31@B!#31-!<6,&e!#a7/e!$Ej0?Q=XO3!#38=dQMF!#38~!#38J!#C{~!#C{5F!#C{2!<<f~!<<fR!#ZO$!#n[$p!#wu&!#D,+!#aO,!#4G%6QL!6=e$44OMfB!#Cq~!#Cq+!#6xBQ!#p|,!#3Z$p!#P<%IfEp+04!6?-+4FO2fA!#6x=!03=+4DO2SMG!#6{9KO2SMH!#6{,5!#6{%4!#C[2CO!#C[2R!#7,4H!#7,eQfR!#C[^TfSO4SMIO3SMJO6!vi&Ip+04L!#7J3Qp+04NfRf}f0Q3G!#7J2fQ1_ff!#7J%B!#7J%K!#7J:}!#7J4J!#7J~!#7J'S!#7J$G!v+6UfTO4SMLO3SM!$a~S4GQMJQMK!#7P<J!#7PJJfR!#7P@I!#7P-!$-H%fgO2SMN!#7S,g!#7S0A!#7SBfQMK!#7S~!#7SD!#3Z~!#3ZER!#CT,!#L0$p+04JfNfJfF!{z$!#3Z+GO2fBf>!#3Z;!<+r+4!<+r$MO!#3Z7LO2SMP!#3Z,6!#3Z%!;%C%QMG!#3P1!<'m4MP!#3PeRfS!#CWMMO6!vB&Jp+04M!#333Rp+04OfSf~f0QM!33^2fgQ1_fg!#33%C!#33%Q!#33:~!#334M!#33~!#33'T!#33$H!#335VfU!#CWWHQMMQMQ!#3,<M!#3,JMfS!#3,@L!#3,-!$,T%fh!#CW/h!#3&0B!#3&BgQMQ!#3&~!#3&B!#CO~!#CO5J!#CO2!<NZ~!<NZR!#]a%p!#my'p!#CY/!#`j,QLrp+048OMfF!#CE~!#6`CT!#_~2iO2SMRp+04Mp!#Oh%LfHp+04N!#6j+IO2fDf@!#6j;H!#6j+GO2SM!>#V-!#6j-NO2SM!$`7,48!#6j%7!#CF2FO!#CF2U!#6t4!$`7fTfU!#CF^WfVO4SMUO3SMVO6Q!vi%Lp+04O!#793!ua$QfUp+01Af0QM!,5z2fiQ1_fi!#7<%E!#7<%W!#7<9!sm&!#7?2V!#7?~!#7?'V!#7?$J!v26XfWO4SMXO3SMY!#7ESJQMVQMW!#7E<V!#7EJVfU!#7E@U!#7E-EQ3P!#7>,j!#7>0D!#7>BiQMW!#7>~!#7><!#3O~!#3O<U!#Oe,Pp!#h@&MfQfMf!z|$O!#3E+JO2fEfAf=!#3E9I!~V,H!vR%!~C,L_!#35,9!#35%!/1g&MS!#3'1V!$AV4_!#3'eUfV!#ByMYO6!v2&Mp+04P!~f4!#QF$fVp+01Bf0Q3P!~f3jQ1_fj!~f&!0QX$SMZ!~f>B!~f5Y!~f~!~f,W!~f%K!~f6YfX!#C#WKQMYQMZ!~`=Y!~`KYfV!~`AX!~`/!$+E%fk!#C#/k!~g1E!~gCjQMZ!~g~!~g<!#Bw~!#Bw5N!#Bw2!<_~~!<_~R!#PF%p!#YA&!$X$$p!$>x'p!#_f'!#40%>QM!#3i%<OMfJ!#C%v!#6OBW!#Bx2lO2SM[p+04Pp!#O1%Of!uO$Q!#6Y+LO2!$A=$!#6Y9K!#6Y+JO2SM\O!#Bx8QO2SM!;~Z,4;!#6i%:!#Bx2IO2SM^!#6v1X!#B{4]!#6veWfX!#B{^ZfYO4SM_O3SM`O6Q!vl%Op+04R!#7;3Wp+04T!'G^$Df0QM[!#7;2lQ1_fl!#7;%!-8B$SMa!#7;=D!#7;4`!#7;~!#7;'Y!#7;$M!v26[fZO4SMbO3SMc!#7ASMQM`QMa!#7A<`!#7AJ`fX!#7A@_!#7A-!>b[&mO2SMd!#7D,m!#7D0G!#7DBlQMa!#7D~!#7D4!#3K~!#3K3X!#_#,dp!#gY&PfTfPfL!{^$!#3A+MO2!$@a$f<!#3A7L!~R,!/tv&!#3>4RO2SMe!#3>,<!#3>%!-b[&M\!#311Y!#314e!#31eXfY!#C%McO6!v?&Pp+04S!~l4Xp+04UfYp+01Ef0QM!'J$3mQ1_fm!~l&I!~l&f!~l>E!~l5c!~l~!~l,Z!~l%N!~l6\f[!#C%WNQMcQMf!~f=c!~fKc!>hX%!~f<b!~f/IQ3Y!~\-n!~\1H!~\CmQMf!~\~!~\4!#Br~!#Br5R!#Br2!'JJ~!'JJR!#<f$!#P4$p!$J;'p!$1%'p!#_1'QM!%:G%MfN!#Bhm!#6:BZ!#B_2oO2SMg!~~$p!#No$fRf!u7$T!#6D+OO2!$?q$f>!#6D7!/rw+4MO2SMhO2SMi!#6J7TO2SMj!#6J,>!#6J%=!#Bb2LO!#^\2[!#6T4j!#6TeZf[!#B_^]f\O4SMkO3SMlO6Q!vl%Rp+04U!#6q3Zp+04W!%o1$Gf0QMg!#6q2oQ1_fo!#6q%!0J=$SMm!#6q=G!#6q4l!#6q~!#6q'\!#6q$P!v26^f]O4SMnO3SMo!#6wSPQMlQMm!#6w<l!#6wJl!>py'!#6w9k!#6w-!$'S%fpO2SMp!#7%,p!#7%0J!#7%BoQMm!#7%~!#7%+!#3:~!#3:&[!#BN,pp!#fa&SfWfS!+{2$!7#Q+4PO2!$?=$f?f;!#305!/_5+4!/_5%!#3&5UO2SMq!#3&,!:HI%4!:HI&Mh!~x2!:H?4Mq!~xf[f\!#BNMoO6!v?&!{+$V!~[4[p+04Xf!}l$Hf0QMp!~[3pQ1_fp!~[&!24R%Mr!~[>H!~[5o!~[~!~[,]!~[%Q!~[6_f^!#BNWQQMoQMr!~U=o!~UKof\!~UAn!~U/!$&N%fq!#^Q/q!~R1K!~RCpQMr!~R~!~R+!#BM~!#BM5V!#BM2!=+9~!=+9R!#@B%p!#Oj'p!#BW/!#^_,QMOp+04DOMfR!#BMd!#60B]!#mN,b!~j$p!#N$$fUf!tw$!'L^+4RO2!$>M$fAf=!#605Q!#60+PO2SMs!#639WO2SMt!#63,A!#63%@!#B72!?9;,!#6=%^!#6=4t!#6=e]f^!#B7^`f_O4SMuO3SMvO6!vi&!#_q%!#6Z2]p+04Zf^p+01Jf0Q3!%mM3rQ1_fr!#6Z%!0/_%Mw!#6Z=J!#6Z4v!#6Z~!#6Z'_!#6Z$S!v26af`O4SMxO3SMy!#6`SSQMvQMw!#6`<v!#6`Jv!?#N'!#6`9u!#6`-!$&D%fsO2SMz!#6c,s!#6c0M!#6cBrQMw!#6c~!#B/_!~tC^!#A~,zp!#ed&VfZfV!&iE$X!~t,SO2!$=g$!#N2%!~t3R!~,,!3]8$M{!~t8XO2SM|!~t-B!~t&!:ci&Ms!~j2_!~j5|!~jf^f_!#B%MyO6!vB&Vp+04Y!~M4^p+04[f_p+01Kf0QMz!~M3sQ1_fs!~M&!/vh$SM}!~M>K!~M5!%H[~!%H[+`!~M%T!~M6bfa!#B%WTQMyQM}!~G=!%HUJMy!?,%'!~G:!%HU/!$%F%ft!#B%/t!~D1N!~DCsQM}!~D~O!#Ay~!#Ay5Z!#Ay2!0=Y~!0=YR!#43%p!#<H&!$6}$p!#w7'p!#]f'!#4$%JQM^!#3Q$HOMfV!#B'[!#6+B`!#]@2uO2SM~p+04Yp!#M^$fXf!t}$!7q]+4UO2!$=3$!#lb%!#662!7r}+4SO2SN!%:x:ZO2SN!%:x,4!7ql%4!7ql24!7ql34!7ql4N!%:uf`fa!#B+^cfbO4SN2O3SN3O6Q!vi%Xp+04[!#6]3`p+04]fap+01Mf0QM!%:x3uQ1_fu!#6]%Q!#6]$N4!#6]=M!#6]3N3!#6]~!#6]'b!#6]$V!v26dfcO4SN5O3SN6!#6cSVQN3QN4!#6c;N3!#6cIN3!?0N'!#6c8N2!#6c-QQ3i!#6\,v!#6\0P!#6\BuQN4!#6\x!~cua!#M_,ip!#dn&Yf]fYf!#g9$!~Y,VO2!$<G$!#Ma'!~Y1U!}j,!/jM&!~V5[O2SN7!~V-E!~V&!+B8&N!%9\2!?I^4N7!~Lfafb!~LMN6O6!v?&Yp+04\!~/4ap+04^fbp+01Nf0Q3i!~/3vQ1_fv!~/&R!~/&8!~/>N!~/56!~/~!~/,c!~/%W!~/6efd!#AfWWQN6QN8!~%=6!~%K6fb!~%A5!~%/!$$8%fw!#Af/w!~01Q!~0CvQN8!~0w!#A^~!#A^5^!#A^2[!#A^~!#A^R[p!#4,'p!$%r'p!#j+'p!#\w'QM!}?$LOMfZ!#ATR!#5fBc!#AK2xO2SN9!~R$!ts$f_f[fWp+04!=Am+4XO2!$;^$!#k_'!#5p0!/jL+4VO2SN:!#5s9]O2SN;!#5s,!=B-%4!=B-24UO2SN!%'j2!=B14N;!#6$ecfd!#AN^ffeO4SN=O3SN>O6Q!vl%!x\$^!#6E3cp+04`fdp+01Pf0QN9!#6E2xQ1_fx!#6E%!04x$SN?!#6E=P!#6E4>!#6E~!#6E'e!#6E$Y!v26gffO4SN@O3SNA!#6KSYQN>QN?!#6K<>!#6KJ>fd!#6K@=!#6K-!$$?%fyO2SNB!#6N,y!#6N0S!#6NBxQN?!#6Np!~_ld!~_,NBp!#c~&\f`f\fX!zr$!~U,YO2!$:r$!#L|+!~U0!87E+4W!uU%!~R6^O2SNC!~R-!86>%4!86>&N:!~E2!8644NC!~Efdfe!#AGMAO6!v?&\p+04_!~$4dp+04afep+01Qf0QNB!~$3yQ1_fy!~$&!/tN$SND!~$>Q!~$5!-xQ~!-xQ'ff!~$%Z!~$6hfg!#AGWZQNAQND!}z=A!}zKAfe!}zA@!}z/UQ3!$&W-z!}p1T!}pCyQND!}po!#A8~!#A85b!#A82!0:n~!0:nR4_p!#eO&]!|g+!#AB+!#\6,QM{p+04POMf^!#A8I!#5NBf!#A/2{O2SNE!te,fbf^fZp+04`!#5X+[O2!$:-$!#jh+!#5X/Z!#5X+YO2SNFO2SNG!#5^7`O2SN!%5l-J!#5^%I!#A22XO!#[W2g!#5h4!%5lfffg!#A/^ifhO4SNIO3SNJO6Q!vl%!xN$a!#6,3fp+04cfgp+01Sf0QN!<8N2f{Q1_f{!#6,%!;s|%NK!#6,=S!#6,4!%5r~!%5r+h!#6,$\!v26jfiO4SNLO3SN!%5rT\QNJQN!%5r<N!%5rJNJfg!#63@!%5r/!@9=&|O2SN!%5r-|!#6=0V!#6=B{QN!%5ri!~Ncg!#@v,Np!#bp&_fcf_f[!za$!~D,\O2!$9B$!#LO+!~D0!=`Y+4!79>%!~>6aO2SNO!~>-!=_:%4!7KU&NF!~42!=_04N!?0B-7!~4Zgfh!#@vMMO6!v?&!ua$b!}o4gp+04dfhp+01Tf0QN!%4S3|Q1_f|!}o&!,a;$SNP!}o>T!}o5!%4V~!%4V+i!}o%]!}o6kfj!#@vW]QNMQNP!}i=!%4VJNMfh!}iA!%4V/!yL&f}!#[?/}!}f1W!}fC|QNP!}fg!#@u~!#@u5f!#@u2c!#@u~!#@uRc!|W$p!#dc&!#oq$p!#YX'p!#[M'!#3e%VQN<!#39$TOMfb!#A#@!#5NBi!#ig,w!tW,fefaf!tS$!,+E+4^O2!$8`$!#ik+!#5N/!,+R+4\O2SNQ!#5Q9cO2SNR!#5Q,!+hz%4!,+a24[O!#@i2!?hV4NR!#5[,9!#5[Yifj!#@i^lfkO4SNSO3SNTO6!vi&!x=$d!#5x3ip+04ffjp+01Vf0Q3w!#5x2~Q1_f~!#5x%!,-N%NU!#5x=V!#5x4T!#5x~!#5x'k!#5x$_!v26mflO4SNVO3SNW!#5~S_QNTQNU!#5~<T!#5~JTfj!#5~@S!#5~-!#}q+1@O2SNX!#6++!s:$!#6/0Y!#6/B~QNU!#6/`!~6Zj!#@^,Xp!#3l'fffbf^!zV$!~6,_O2!$7z$!#K~+!~60!8UV+4]O2O2SNY!~68dO2SN!>&A,4!8SX%4!7+]&NQ!~+2k!~+5!>%',f:f6!~+Xjfk!#@aMWO6!vB&bp+04e!}g4jp+04gfkp+01Wf0QNX!}g2!y0%!vK$!'dM'!+2S$SN[!}m>W!}m5W!}m~!}m,l!}m%`!}m6nfm!#@gW`QNWQN!&M%<NW!}gKWfk!}gAV!}g/!#}#+1A!#@j-!s7$!}d1Z!}dB!x,%N!&M<_!#@h~!#@h5j!#@h2!8bG~!8bGR!#J&$f!|c$p!#d1'p!#Ms'p!#Z}'QNGp+04XOMff!#@^7!#5EBl!#ZM1p!>}&%N\!tL,fhfdf!tH$f!#5R+aO2!$7>$!#i-+!#5R/!8%L+4_O2SN!=~G-!#5R-fO2SN^!#5R,P!#5R%O!#@b2^O!#@b2m!#5\4^!#5\,<f8!#5\Wlfm!#@b^ofnO4SN_O3SN`O6Q!vi%!x2$g!#5y3lp+04ifmp+01Yf0QN\!#5y5!=B1%1!-0Y%4!+qz$SN!%0|>Y!#5y4!%0|~!%0|+n!#5y$b!v86pfoO4SNbO3SN!%0|TbQN`QN!%0|<N!%0|JN`fm!#6#@!%0|/]Q3|!#5u0C!#5u0\!#5uEBQN!%0xY!~-Qm!#K],|p!#3L'fifefa!zA$!}y,bO2!$6^$!#K_+!}y0!'_@+4!'_@3!}v+gO2SNd!}v-!'_M%4!'_M&N]!}l2!'_C4Nd!}l-=f9f5!}lVmfn!#@JMcO6!v?&!}=$h!}O4mp+04jfnp+01Zf0Q3|!}O6!3Ap%1C!}O&!-K}%Ne!}O>Z!}O5!%/_~!%/_+o!}O%c!}O6qfp!#@JWcQNcQNe!}I=!%/_JNcfn!}IA!%/_/!#|&+1D!#@J2D!}S1]!}SFCQNe!}SW!#@B~!#@B5n!#@B2!7fz~!7fzR4kp!#Ih&i!|`$p!#@L/!#ZJ,QN!$@I%Mfj!#@B-!#51Bo!#@95EO2SNf!t>+gfkfgf!t:$!>7k+4dO2!$6+$!#hI+!#5>/!7_Y+4bO2SNg!#5A9iO2SN!'mh,4!>8+%4!>8+2!#hr$i!#5N05!>8/4N!?Mb-?f;f7!#5NUofp!#@<^rfqO4SNjO3SNkO6Q!vl%gp+04j!#5k3op+04l!6,F$\f0QNf!#5k5!?1T&E!#5k%!,EM%Nl!#5k=\!#5k4k!#5k~!#5k'q!#5k$e!v86sfrO4SNmO3SNn!#5qSeQNkQNl!#5q<k!#5qJkfp!#5q@j!#5q-!|'-FO2SNo!#5t0F!#5t0_!#5tEEQNl!#5tP!~,Hp!#Y_,!yn$!#3=$flfhfd!z=$!}x,eO2!$5O$!#K5+!}x0!'n$+4!'n$;4jO2SNp!}u-!'n$%4!'n$&Ng!}h2!'mv4Np!}h-!$\e$4!}hS50fq!#@8MnO6!v?&hp+04k!}K350p+04mfqp+01]f0QNo!}K6F!}K&F!}K&!-?$%Nq!}K>]!}K5n!}K~!}K,r!}K%f!}K6tfs!#@8WfQNnQNq!}E=n!}EKnfq!}EAm!}E/aQ4!#@-1G!}81`!}8FFQNq!}8O!#?~~!#?~5r!#?~2o!#?~~!#?~R!|I$np!#II&!#Sw$!|]+!#Y`,!#3R%bQNi!~~%`OMfn!#@0$!#4x?r!#@#5HO2SNrp!#AN'fnfjf!t6$l!#5,+gO2!$4|$!#gj+!#5,/!'c:+4eO2SNsO2SNt!#537lO2SN!=x\,4V!#53%U!#@&2dO!#Y=153!#5=4!=wP,!$z6%6!#5=S2fs!#@#^uftO4SNvO3SNwO6Q!vl%jp+04m!#5Z3!ui$ofsp+01_f0QNr!#5Z5!3S]%1H!#5Z%!-K|$SNx!#5Z=_!#5Z4w!#5Z~!#5Z't!#5Z$h!v86vfuO4SNyO3SNz!#5`ShQNwQNx!#5`<w!#5`Jwfs!#5`@v!#5`-!#{V+1IO2SN{!#5m0I!#5m0b!#5mEHQNx!#5mH!}t?s!#?n,{p!#3$&kfofkf!~|$!>S=+4hO2!$4G$!#Jj+!}g0!>Tr+4!}?$!}a8mO2SN!%'0-!>SS%4!>SS&N!%'0154!}W5!%'0-!$[0%OOf3!}WP3ft!#?nMzO6!v?&kp+04n!}:43!#@j$tp+01`f0QN{!}:6!?Jr&I!}:&d!}:&!%'6>`!}:5z!}:~!}:,u!}:%i!}:6wfv!#?nWiQNzQN!%'6<Nz!}4Kzft!}4Ay!}4/!#zT+1J!#Y$2J!}11c!}1FIQN!%'?G!#?p~!#?p5v!#?p2s!#?p~!#?pQ!|/%2p+051!#I-+!#3x+p!#Y6'QNt!|&$OMfr!#?f$!#4g6u!#4g+!&zy$!#@s$fqfmfip+04o!#4g+jO2!$3`$!#fm+!#4g/i!#4g+hO2SN~!#4j9oO2SO0!#4j,Y!#4j%X!#?M2!@K>0p+056!#4t3O0!#4t,!$wr%OOf5!#4tO5fv!#?M^xfwO4!1B:$O2O6!vi&m!wg$!#5935!#@f$vp+01bf0Q47!#595K!#59%K!#59%!9=4%O3!#59=b!#593O2!#59~!#59'w!#59$k!v86yfxO4SO4O3SO5!#5?SkQO2QO3!#5?;!v'%!#5?EO2fv!#5??!,qx%!#4l%fQ4U!#550L!#550e!#55EKQO3!#55@!}F6v!}F-Up!#K@'frfnfj!yf$!}F,kO2!$2p$!#Ir+!}F0!'hB+4iO2O2SO6!}F750O!:/k$!}F+Z!}F&!>k|&N~!}<27!}<5!%$T-!$Y3%OOf6QLef2!}<;2!}<26fw!}<MO5O6!vB&np+051!|w46p+053fwp+01cf0Q4U!|w6!=eQ%1!+F,%4g!|w&!%$Z>c!|w55!|w~!|w,x!|w%l!|w6zfy!#?2WlQO5QO!%$Z<O5!|qK5fw!|qA4!|q/!#y9+1M!#?22M!|{1f!|{FLQO!%$c?!#?&~!#?&5z!#?&2w!#?&~!#?&R7!|++5p+054p!#?4/!#X:,QO6p+04hOMfv!#?&$!#4Y,x!#WX5NO2SO9!sv,ftfpflp+052!#4f+mO2!$2+$!#ec+!#4f/l!#4f+kO2SO!%#G952O2SO!%#G-\!#4f%[!#?-2jO!#?-29!#4p4!%#D-!$uY%OOf8QLef4!#4p:4!#4p18fy!#?-^{fzO4SO<O3SO=O6Q!vi%0p+053!#5538!x/$fyp+01ef0QO9!#555N!#55%N!#55%i!#55%>!#55=e!#554=!#55~!#55'z!#55$n!v86|f{O4SO?O3SO@!#5;SnQO=QO>!#5;<=!#5;J=fy!#5;@<!#5;-!?1{,OO2SOA!#5>0O!#5>0h!#5>ENQO>!#5>8!}O,y!}O,OAp!#JM'fufqfm!yb$!}B,nO2!$1M$!#IL+!}B0m!|S,l!t6'!}?43O2SOB!}?-]!}?&!2lF&O!$~415:!}55B!}5-!$WF%OOf9QLef5Q!6\P1!}5'5!}529fzf1!#?#K@O6!v?&1p+054!|p4!}4$6!05p$ff1QOA!|p6O!|p&O!|p&j!|p&C!|p>ff1!|p3!'B\~!'B\+{f!#ck$!|p6}f|!#?#WoQO@QOC!|j=!'BVJO@fz!|jA!'BV/jQ4T!|]+2p+01P!|]1i!|]A!}8&OC!|]7!#>m~!#>m5~!#>m2{!#>m~!#>mR;!}h$!{w+!#9n$p!#>w&!#W7,!#3:%!'o=+4mO2SOD!~s%lOMfzO7f0!#4U%{!#>~5!:Kd$!t#&fwfsfo!t<$!sH+50O2!$0n$!#dp+!#4_/!?&0+4n!#4_;5O2SO!'Cx-!?$i%!%4~&QOD!#4_1!?$_4O!'Cx-!$sQ%OOf;QLef7Q2df3!#4_58!#4_1<f}f4!#>n[p!?ce$O4SOFO3SOGO6!vi,RO2SOH!vl+7!#543<p+059f}p+01if4QOH!#545!?ox&R!#54%!7h|$SOI!#54=if4!#542G!#54~!#54'~f!#YR$!vH9!vM%O4SOJO3SOK!#5@R52QOGQOI!#5@<G!#5@JGf}!#5@@!7VF,;f!?Ai,SO2SOL!#5M'5!s:$!#5M0l!#5M@4!x<%OI!#5M7!zd%9!zd2=f~f5!#<EKKO6QOLp!#3'&8!z74=p+05:!@6v$jf5QOL!z76!2U+%1S!z7&!8:-%OM!z7>jf5!z73K!z7~!z7+!}>%!#Vm$!z:9!1It$!#<NV53QOKQOM!z4=K!z4KKf~!z4AJ!z4/nQ4!$j]+6p+01T!z#1m!z#A!zZ&OM!z#5!#<L~!#<L4p!?s]$!#<O/!wx$!#<R~!#<RR?p+05>!|++!#7B$p!#<\&!#T_,!{}%5!'g[+5!'g[&50OMf~!#TU$Nf;!}z2!|c$Bf8!#9c_!?n>$O4SONO3SOO!#9f-VO2SOP!u%+;!~U4@!uT'!{t%mf8QOP!~X6!?zV&V!~X%5!,_3$SOQ!~X>mf8!~X3O!~X~!~X0Cf!#JF$!vQ9E!vV$O4SORO3SOS!~^T6QOOQO!':z<OO!~^KO!wB$!~aAN!~a/q!xL,WO2SO!#H>+!|O$W!~n1p!~nA8!xB%O!';15!zg0A!vr&!#9fKSO6QOTp!|?'<!z74Ap!|j&!?v9$nf9QOT!z76!:k[%1W!z7&!3i@%O!$}R>nf9!z73S!z7~!z70Df:p+057!z79F!z<$!#9iW7QOSQO!$}U<OS!z1KS!w<$!z1AR!z1/rQ4[!y|+!z8$X!y|1q!y|A!zW&O!$}N3!#9j~!#9j8G!#9j5!?83~!?83R5Cp+05B!|0+!#7F'!#9t$!#O\,!#9j%6!#9j+5!#9j&4OM!xQ&!B'p&!t$'1Ef;!#9c_!/Z#$!{#$!#9],!:kT$!tl%!,0Z35D!uD'!{e$21f<!s`,Z!-=^$!~S2!@,0&!+vL%5!1j;$SOV!~S=21f<!~S2!u78!?zt$O4SOWO3SOX!~v~!~v0Gf!#H0$!td9I!ti$O4SOYO3SOZ!~|T:QOXQOV!~|=X!~|KX!xP%!~|@W!~|/u!x<,[O2SO!#31+=!s:$!#310t!#31@<!xe%OV!#313!yj1Ep!|5&!zP$22f=QO[!y`6!:t6%1!+p?%5!+}-%O\!y`>2f=!#952Z!y=~!y=0Hf>!|X$!y=9J!yB$!#95W;QOZQO\!y7=Z!y7KZ!|P%!y7@Y!y7/vQ4^!y&+>p+01\!y&1u!y&A!y]&O\!y&1!#93~!#938K!#935!?B$~!?B$R5Gp+05F!|-+!#6w'!#9=$!#L=,!#93%!#w4+59!#93&8!#93$GO!BPM,!t&+Dp!#4[%24f!,2r+1]!#7l7]!}2&!+iB%5!,uJ$!}/>5f@!#7iFL!wR$O4SO]O3SO^!}R~!}R0Kf!#F3$!td9!@,2$O4SO_O3SO`!}XT>QO^!vH&!+ld%O!%$a<O^!}eK!&Wu$!}eA]!}e/y!xF,!+]k-!u[$_!}o1x!}oA!xt$^QO!%$n1!xe36fA!#6n2`!xB~!xB0LfB!|%$!xB9N!xG$!#6nW?QO!+Tc%5!,},%Ob!x<=!%,wJO`!{b%!x<@!%,z/zQ4a!x2+Bp+01`!x21y!x2A!xe&Ob!x2/!#6y~!#6y8O!#6y5L!#6y~!#6yRKp+05Jp+05!xb$Hp!#7'/!#IL,!#6y%>!#6y+=!#6y&<!#6y$KO7f0!|008fC!#5oFPp!0,U%OcO3SOd!|S~!|S0Of!#Bm$!td9Qp!/#I%OeO3SOf!|YTBQO!+5$%5!+Qt%Og!|Y=d!|YKd!~@$!|YA!/8;-!@_k&p+01c!#5o,E!s7$!|c1|!|cADp+01bQOg!|c0!#5X/f!x'~!x'0PfF!z`$!x'9R!x0$!#5XWCQO!+%[%5!6s8$SO!,V0<Of!w}Kf!{K%!w}@e!w}/~Q4!'FH+Fp+01d!ws1}!wsA!xN&O!,V/,!#5V~!#5V8S!#5V5P!#5V~!#5VROp+05Np+05Mp+05Lp!#5`/!#Eo,!#5V%!+P1+5A!#5V&@!#5V$O!#jM$!#5A?S!z[$!$ET$!|6~!|6-Rf!#7z$!t^9T!tc$O4SOiO3SOj!|<TFQO!'bf%5!6LC$SOk!|<=j!|<Kj!vF%!|<@i!|<-p!@e}+p+01g!#5>,I!s7$!|I0p+01!+0<AHp+01fQOk!|L-!u{<G!v{9U!w$$O4SOlO3SO!'J'%5!+69%O!,PA<O!,PAJOm!x-%!vF@l!vF2CQ4g!v<+Jp+01h!v<4!+#NA!vr&O!,PP'!#3`~!#3`8W!#3`5T!#3`~!#3`R!y0$Rp+05Qp+05Pp!#3j/!#BV,!#3`%!+3W+5E!#3`&D!#3`$SO7f0!z::I!z:9Wp+01VO4O3!z4&D!#Q|$!z1;!sk8X!sp$O4SOoO3SO!,K-JOp!tK%!zT@o!zT2!@ya,!'k#-!uv$k!z^4!'k,ALp+01!#4F&!'{n$!zh+!uvNY!u{$O4SOqO3SOr!uvKr!vV%!uv@q!uv2GQ4j!ul+Np+01l!ul4F!ulA!vJ&!ul%F!ul-!}T~!}T:[!}T6!>eC~!>eCR5Wp+05Vp+05Up+05Tp!}^0!#>T,!}T&!A:h+5I!}T'H!}T%W!#>6$!yjJ[p+01ZO4O!&jAJ!sl8\!sq$O4SOs!21i$Z!z+As!z+2J!||,o!||-Q!s7$!z64I!z6APp+01n!z6&I!z6/!uV\]!u[$O4SOt!uV%!'KS@Ot!uV2KQ4m!uL+Rp+020!uL4!'KRA!v&&!uL%J!uL+!|Z~!|Z:_!|Z6!A+3~!A+3R5[p+05Zp+05Yp+05X!|d1!#;N,!|Z&!'XB+5M!|Z'L!|Z%[!|Z%!yJX_p+01^O4!yG%]!yG@!s^/!@@o$!$g8/p!@k@+p+023!|1-U!s7$!yc4!'6~ATp+02!-\c%5M!yc,!tpIa!tu$!tp4OQ4!&P@+Vp+024!tf4!',HA!uD&!tf%!4E\%4!{I~!{I:c!{I6!A+J~!A+JR5!zv$^p+05]p+05\!{S1!#9C,!{I&!'9[+5Q!{I'P!{I%_!#P5'!xdB!@@&%!xd3!'}t+26!zV-X!s7$!xn4!&{ZA!s\&!xn%Q!xn'!/XO4L5!sJ&!3u/$!/Bt'Z!#`u$!/XK,!yS~!yS:g!yS6!A&_~!A&_R5cp+05bp+05ap+05`!y]1!#6<,!yS&!3j++5U!yS'T!yS%c!yS$!w`8U!w`1\p+02:!w`%!sT,!/:W'1O2O1!s`&V!s`1]p+02;f1!~g~!~g<k!x:6!;4@~!;4@R5gp+05fp+05ep+05d!xD1!#3,,!x:&!&Y^+5Y!x:'X!x:%g!$\n&!w^/3!w^-X!w^1`p+02>f4!5A`$!4?h$!$]I02?!t/%!z&+!@V#$bp!/Xt%5!%EI+5!':$$!@o8$Vp!#da&Np!$'5&Fp+01B!AmG,!uL&!uD'\!#Me&^!$]g2cO2SO!%N8$SOv!t`%!&B6%5!&B625!&B635!&B64O!%N;-y!$mQ$OOfiQLefeQ!C=<0!v6$!zt~!zt8o!zt6!:MJ~!:MJR5k!vw$p+05ip+05hp!z~0!#4N,!xV&!&<V+5]!zt'\OMf0!uZ$13G!/#x+Ovp!8cC%O!7/-'!zI$QOwO3SOxeQOx!/#s15!1#%-Oy!s]/mQOyO3SOzeQOz!/#s-5!0~~/5!0~~DO{!s~-3EQO{O3SO|eQO|!/#s1!|H&SO}!-~o$5]!/#v0O}O1SO~!-zB'!v2$3SP0!/#vBO}QO!3Nz%QO!4Go'5!1#9'5!1#9N!#9%$!1#9+!tT$<O<p+02AO4QP0!/#y75gO2SP1O2SP2Q1RQP1!/#y$P!-{o%!s<,!/#y$P4Q5=QP2QP3!sB-!/#y%P2QP2!/#y%P!}G$1!s1%QP2!/#yEP1!ss$!v-$P1!/#y43OO4QP4!/#y'!uQ%2SP5O!/#|,P5O1O2!2>_%BX!zv&!-~f15!0~c4!s9&SP6Q!-~f45!/x++P6!s6%!-~f,5!06e%1!07_+5!0~`45!0~`45cO2SP7!s0%!/%@-5!0~`/P7Q!/%@35dO2SP8Q1@Q5fp!4X5$!sh$!09W&7!/ft0p+039!/5>/!-nI%!0|4Q65O2SP!7?&/P9O2SP:!08&767O!7?,I!07|/61!/AU-C!0c936:O2SP;!081,3CQP;f>!sb$f?fBp+!4dZ$5U!081~!081,!0`6G!#3x'5!$I;&Z!#=\&!1ig$!s;%!1A`&@!$9a-kp!#7B%1mp+02X!%[h,2A!$9a62!$&t%2Af0!$9V,!}&$3f!{m$[f0O6!t3/jp!#@T%!@n9$WfbQ4y!t%6!#6u%2!#=<'!$:\'!u>/!#7,&@!#hl9bp+020!/Vo$!tc$G!s\$f1O6!sX:ap!@^s%5\!1m;'!t:%!007&!/E1&HE!3bI+f4!sH$f!:Xe&@QF>!s8$O3!30F%after!uw'2Z!t4$fe!tr'5c!#=g%!us%1Q1QO4SP<QKeQ1QO1p!#C^%2;!/hp&;!sA'!s-'O3!#xJ'!si&!#x/~!#x/'20ffp!#=[%22!#wf:5A!u$-O2fMO4f1O<!#y{~!#y{-!w0'!#ZW%1@QP<O3OBp,:mode!wc,kp!<CY&!uM-5dp!7{^%5!zQ$<f0!%+i%O<!C9K5!v#%4p,;hroom!t',!{W$!$S;%g!s~'5ep!7lm%5`p+06!x'$=f1f3!/Al/!#<='iO!/Av'32O2SP=!#@M-EQP=O3SP>eQP>!#A+2a!#A+,P?!#@+-3QP?O3SP@eQP@!#A+/b!#A+/!#9}&!#A+<PA!s~/KQPAO3SPBeQPB!#A+5EO2SPC!#?}%c!#A+0PCO1SPDQP7O3SPE!#@zBPCQP!72W&PD!#@z'c!#@z'c!#@zN!xe$c!#@z+c!#@z+GO4QPE!#@z8mO2SPFO2SPGQ1RQP!6%x%P!<fb%!s<,!#@z%IQ5=QPGQPH!sB-!#@z&GQP!6%x&P!6%x+!s=$!#@zFF!ss$!v-%F!#@z5UO4QPI!#@z/GO2SPJ!#@z/JO1SPKO2!09Y15g!#?d4g!#?d4gO2SPL!s0%!#?d/g!#?d/L!#?d5hO2SPMQ!#?d';!#?d1;!#?d4=!#>F6JzQJ|QJ}Q!1<~T6;O2SP!?S>$SP!x['PNO!0Pt86=O2SPP!tS6SPQ!0%18J{!x,$!0\Yv!/:5EIQK;!/tC+!0<GOPf1!1#C2!0<G&68p!#TM$!sd$!/~/~!/~/+!0zaH+05EO>g069D!#7Z5!#6x$3O5p!-{P%!s7$5mp!#7`&]!#Vj5j!#74%SPRO2SPS!$Dg$5k!#>w%PR!w2$!3%255l!%J7$!9<N$!t4$2^!#?4&p!;\3$`Q1:QPSO2Q53QPR!#8^+PRp!93r%PT!#8L-FQPTO3SPUeSPVQPU!#8O2b!#8O-W!#7O-4QPWO3SPXeSPYQPX!#8R/c!#8R/c!#8RDZ!t%/LQPZO3SP[eSP\QP[!#8U5FO2SP]!#7X%d!#8U1]O1SP^QP8O3SP_!#8UC]QP!0Il%QP^!#8U'd!#8U'd!#8UNd!s'$!#8U+d!#8U+HO4SP`QP_!#8X8nO2SPaO2SPbQ1RQPa!#8X%!?}~%!s<,!#8X%dQ5=QPbQPc!sB-!#8X&bQPb!#8X&b!#8X+bQPb!#8XFa!ss$!v1%a!#8X5VO4SPeQPd!#8[/HO2SPfO1SPg!#8^,!s7$hO2SPi!/T$+BO2SPjO1SPk!sQ-!1#w$Pl!#9'+!s^$m!#9-2h!#8W+M!s6%!#8y/h!#8y/M!#8y'SPn!#8|+iO2SPoQ!#8|'!8\+$SPp!#9#+<!#9#4>!#7R7!3&bKP!#:2$SP!1UX&P;!#8i:<O2SP!<V56SPt!2,|=!#QG-?O2SPu!06$$!2-9?6@QPuf!}2$dp!/;v%!'%}$b!2-9}!#7%GO2!z0$2_QL!#t-$YO1SPvQPvQ!&^S/!{2%!%%?+63!#76'of!#fr,P!6Pa$SPwO2SPxf1f0O7Q1Pf0!}:&O2i3Y2lopB013YO2i3Z2tp!s4$ZO2i3[1O!s3$!DI8Jp+05fO6SPy!u8$!u#=2!tz$!tT$!t%NhO!@U855l!#9['zO2SP{!u]2!-:M$!uW&!uQ%!|F%L<!tg61!tb$!s^$!tgNg!tg8k!tg+|O2SP}!}@$!tj0l!tj,!sW$Q>]!tY,!#<N,QPyQPSp!#gB&k!si$p!#W:&!ALg$59Q!#:t$!#:@$!#9C$!#7%$!#4l$PgQPiQPkQPlQPmQPnQ!~q%PpQ!~3JPrQ!}F8IbQI!96`$6@!2EQ}!|RI!000&:!#YM,!vj-!#@?-PSQ!2dl%3a!xk1n!#Q+'!#?a$fiQP}Q1\f0p,7L_fdrop!sX0!#?|$!sN&!#ZM4G!#ZM%Gp+05bO2O4SP~Q1\O3SQ0p!1gw%!st:!#\S'GO2SQ1QQ0QQ0f!4R;+2!:H9$!3BY+P{O2SQ!yp&!3BO'P|Q1@Q7!/TO$!#SD,P|p!9OM%Q3!#Ad-GQQ3O3SQ4eSQ5QQ!64S25c!#Ad,Q6!#@a-5QQ6O3SQ7eSQ8QQ7!#Ad/d!#Ad/d!#AdCQ9!t%/MQQ9O3SQ:eSQ;QQ:!#Ad+PJ!#@Z%e!#AW,P!5#'+5!5EI$Q<!#AYCJQP!1w9&PK!#AY'e!#AY'e!#AYNe!s'$!#AY+e!#AY+IO4SQ=QQ<!#AY8oO2SQ>O2SQ?Q1RQQ>!#AY$Q!C%}%!s<,!#AY$QAQ5=QQ?QQ@!sB-!#AY%Q?QQ?!#AY%Q?!#AY'!s=$!#AYEQ>!ss$!v1$Q>!#AY5WO4SQBQQA!#AY/IO2SQCO1SQD!#A-+!s7%EO2SQF!#AY+CO2SQGO1SQH!sQ-!s7$!sl$J!#A\+iO2SQK!#A\2!<ru'QPo!s6%!#A\/i!#A\/o!#A\+QL!y8,jO2SQ!#SZ,!#S7$SQN!#A\+=!#A\4?!#@E6QO!#6OHOQPQ!0`oJ!0JS4!0;TJ!/l?/n!3CV/QP!/j~/!0;{@!s6&9!3/22SQ!9qMfL]!#St%SQR!/ca\AeO!0ITf!09n%W!0<|N!/hGE!60t+Q!1^eZH1!61UN!0<3$W!0;}n!0;w%SQT!zf96lQ!2TU$!0;q-!2TR$5O2!3zR'7f5O3SQU!#5Q&_f6!0:Q+SQVf7O2!3Uk&5!sE&f!|w3!s+8!0I}ISQWf!0Yd%3I!#u84@O2SQX!1|s$QYQ!$1y'!5#l$QZp!14D%67QQXp+02\f>f@fDfIp+03Z!6Ra}!#u@H!#>J%}O2SQ[Q53QP|Q!#=_$!#='$!#<-$!#9w$!#7b$QDQQFQQHQQJQQKQQLQ!#5d$QNQ!#4~`!#No'QY!#NZAAQQX!#NZ$ep!/Z^%!'7`$c!#NZ~!#NZHSQ\O!3@u&Q1O2Q53!#A^%!vt~!vt?!0?w/3`!#}H,67p!1:A%QY!zf'3`!0?w3QX!wE3!sb'2\f@fDp!2~|&^p!1+>&!w]4!0?z|!#S9KQ1@!3mG72!&^?%2Hp!$'q%Q]!#b3%SQ^f0O2f0i3\3HxxpB013\!#A'$O<QL<!#vs%2St!&A0+8]Q!#T;5!#RC<!'dW%!/eG%7Q1oQ1[!s%$O!#gI$K!/yn$@f0O3SQ_O2SQ`Q1PQKQ!s>/a!z2&!#Po362O2SQ!;4r$!s$'i3]2iv!uE$]!v06!@WA'p!#\^%Qc!#~x&3!#S+2O2i3^3sp!/Md$^!s=&[O2i3_2m!s<%_O2i3`2s!s4%!#wH$QL<!vOZ6p+06!vR=!v;%!v->1O2SQ!'6Z$SQe!v1'!v'<!A$Y'p!#qB%Qf!v'>!u|3!uv%p+05oQL<!u_Q5p+064p+063!ub[0O2SQg!xj&SQh!ubB!&Nc%2Kp+05f!$+^+!u_DQ1Z!#Zj0!uL=!uG%!zW$Q1Z!uMPQ!-MB$SQiO2SQjO2SQk!uF@J!uF&J!#Mk%SQl!~9+m!uL=p+05k!#]2A!u8%!yf$Q1Zp+05m!u@NP!6F^$SQ!B%[$Qo!u=@!$r|%2Ip!$8`%Qp!w`<!#L6$!#]L7!t|%!}4%!u%%lp+05j!u+CPxO2SQq!tq-Q^!tG,!sn$!#]%/!t1%!{Z%!t6%kp!$EL&l!#583!vY$QQ_!#z6$QaQQ!zb-SQrQQ0!#r=$Bg06:`Q1[QQrQP~Q1\!#WZ/!ss,p!#k?$!su$]!3s//!#<r~!#<r=p!0-==!3kW:5|!4_a-!sM3Ht!38/6!#O??Gw!0r@/!#O&6Guf3Q!3l&H!#N;D!3f{-!#LxU!0d$4Bi!3l0$Qs!#N,N!#MX^!3kP~!3kP%!0c{$!6}Y'!$#xB!3iyB!3XW'@qO3Q6IQQs!$$',!06|v!s+$!06_?BuQ!0dC$!=vA+3QI<!#OI':f!+U&%1PQQVf:O2Q!7v+$!3QL+!Au^%!14#+:O!0de%!0re%1Pf7f!98h'f8!s>%_f!DS`&O!#OvD!#P&N!3QU5f0QQYQ!#OW&!#L-<!#Om$!#Ge%p+06A!#Ow/!#Gd&4cO!#GT$!#P%~!#P%@Q[QQ!%^r&P!#84$!#Ea&QP!CP1%!#E\+!s9$QQ[O2O2eg06;A!#7P$O2O6!#k4'!s$%9O;!#k<-!#iF05m!#jd&O7g06;bp!#rg-!As}$_f!':d+2HO2SQtQQ^QQ]Q!5Xd0p+035p!$90%1SQu!57#%Qu!56q-5c!56q3p!:6n%!56t+p+03=!0LS'!5Xm-Qvf!x;$J!#k1+!#=Q$Pf0QQp!#9r'!#ji+z!t,&SQ!$X{/HQQwO3SQxeSQyQQ!$X~3d!#ji-z!#if-6QQzO3SQ{eSQ|QQ{!#ji/e!#ji/e!#jiD}!t%/NQQ}O3SQ~eSR0QQ~!#ji,f!v]&f!#ji-h!#dW+fO2O3SR1!#jiCfQP!2Un&Ph!#ji'f!#ji'f!#jiNf!s'$!#ji+f!#ji+JO4SR2QR1!#ji/QgO2SR3Q1RQQg!#j\$R!$jM%!s<,!#j\$R5Q5=QR3QR4!sB-!#j\%R3QR3!#j\%R3!#j\'!s=$!#j\Fg!ss$!u|$Qg!#j\5XO4SR6QR5!#j\/JO2SR7O1SR8!#h>&UQ!s7%9O2SR:!#j\+DO2SR;O1SR<!sQ-!s7$=O2SR>!#j\+jO2SR?!#j\2j!#j:'QM!s6%!#j\/j!#j\-Q!$,:,R!$?s,kO2SR!u[$!#j\$!$+l$SR!5@Q%!s9$!#j\4!6uK6SRC!$,:K!2~u%R!#mx&Ps!$,::>O!5po7RE!#C\?!$>z1B2!0~qY8SQB3!#f4PI!87k&SRF!#=lM!#=H,7D!10R%_!8a2$O2!#;N9!0Ix'6!2@<$p!$?N%2!$tv$!5ps}!#cRNQt!#_['HQ!#6G$!#5k$!#4n$!~_%!|W%R8QR:QR<QR>QR?QR@Q!zY%RBQ!ysJRDQ!y17!#_[1a!#_[-8p!1[M%!#gm-AO2SRG!1B`&!1t{$a!#_p3RG!#_p1B!wI,!#_p&[p!1e''p!0@&&gp!'u6&d!#_p~!#_pN!#Cu%p!4CW$Rf0Q1_QQpQ!7`_3!#=]%6p!$>8%1SR!75N&R!75N/5d!#=]76!#=]3>!#=]6!2WW$O2!4N032J!1|e+Q!&ah$1Q5U!#=e+Qnp!:2i%RI!#=e-JQRIO3SRJeQRJ!#=b2f!#=b,RK!#<_-8QRKO3SRLeQRL!#=_/g!#=_/g!#=_CR!0qW-3PQRMO3SRNeQRN!#=\+R7!v\&h!#=\,R9QP!sS$O!#=RBR7QR!5Rl&R9!#=R'h!#=R'h!#=RNh!s'$!#=R+h!#=R+LO4QRO!#=O0bO2SRPQ1RQQ!;~%%RQ!#=O%!s<+!#=O%RQ5=QRPQRQ!sB-!#=O&PQRP!#=O&P!#=O+PQRP!#=OFb!ss$!#=O$b!#=O5ZO4QRR!#=L/LO2SRS!$U:-R!-ZO$>|!{e9=!#<&%O1SRT!{e'T!{e0k!{e8=!{e4E!{e9SRU!t^0U!t^'!#>{$GO2SRV!sH0!-@V$!#>r'm!$W34!:|8+!#>>'mO2SRW!s0%!#>|/m!#>|-RW!$W35nO!2oS%p!9%A$!$W0/A!#>s4C!#=_5!#>pK!A9d/P!A9d2RG!t&8!$'$C!2~c2!#Z=$=f!9BjI!24?T!4C&,qO3SRXQ!5&504!0ex-W!tDPO!#Z^C6bQRX!#V}+6!#VsS!1Xh:!#~I&0f2!;Nh$!4_p$Of5Q1R!AUq$1!;}#'!2[#&!#U3?!1Xf12`fG!#8C$G!#Vq$p!>4t%6;O2!#:B;M!sG&O1SR!5~}&R!5~}/6;!}[8M!}[4U!#:B>!so$fG!tv%F!9#S/!#=hki3a5cst!0c:%a!s;$!#BdH7PO4QHRQQmf1O!5,|%{!#60$O=!7-h%jQQ]QQv!1J~$op!#jm%25fk!$G5L27O6SRZQPx!#Ub+IO2SR[p!#h@&np!#hW,!$H5KiO6f_p+05<!#U$+I!z6$Pf0QQo!#U$'!#hL%w!sB%!#>j$!4#K5Pw!#?n%SR\!#>_-IQR\O3SR]eSR^QR]!#>b2e!#>b-_!#=b-7QR_O3SR`eSRaQR`!#>e/f!#>e/f!#>eDb!t%/OQRbO3SRceSRdQRc!#>h+Q!$m9&g!#>h,QEQPLO3SRe!#>hBQCQQ!3>i&Q!4]A'5g!#>h'g!#>hNg!s'$!#>h+g!#>h+KO4SRfQRe!#>k0dO2SRgQ1RQQ!AYR%R!Ds=%!s<,!#>k%iQ5=QRgQRh!sB-!#>k&gQRg!#>k&g!#>k+gQRg!#>kFd!ss$!u|%d!#>k5YO4SRjQRi!#>n/KO2SRkO1SRl!#<o,!=wZ$R!2H:,EO2SRnO1SRo!sN-n!sN%p!#=B+kO2SRq!#=E2!3\Q'QRA!s6%!#=8/k!#=8/A!#U6,r!#=;+lO2SRsQ!#=>'!$@F$SRt!#=A+?!#=A4A!#Sz7u!#=DK!$l^$SRv!#=G&!:6@1!#=f&!t03w!#Ny5QTQ!$7Y,K!$7Y4BO2SR!;6]$SRy!$7Y+TO2!6Ss$Kp+069QRxp+02^!#f]%Kp+03\!$7V~!$7VGQqQ53QPwQ!#3y$!#3E$!~H%!|C%!z;%RlQRmQRoQRpQRqQRrQ!xC%RtQ!w]JRvQ!v}8!$7K&Ry!$7KACQRx!$7K$gp!$l{%!+H7$e!$7K~!$7KIRz!$7K'R[O2SR{!#Vq%I!vw~!vwA!#Vq0b!#Vq-9p!0wH%Ry!z^'3b!#V\4x!wH3!sb'2^!#V\&\p!#VW&a!w`8!#V\~!#V\GSR|O6!#=N14|Q1Jfl!#=S$4!#=S5!sG&!#=X&!sI&g06=LSR}Q1Jfk!ss%!#Cz'JO!22B$!#lt'R~g06>l!sR,f?f:O5O5!t'&!sg&!$'N%!#Dq%R!8bJ%O4Q!t5%lQQl!#E/57p!$U&%1SS0!#E/%S0!#Od/e!#E/77!#E/3?!#o&7S1f1!ty+!tS$1_QQl!tu&S1!tu+50Q10QBQQJqQ5wO2Q1!>QD%fnp!$5B-!60H'!6/K&f1QJqg06@LSS2QJqO!>;C'fmp!$3@-QJs!t81!u|+9!#>#&1SS3!tL2oQQc!u&$c!tH7S3QS2QS3!tC-nQQf!sW$fQ2U!sA%2!7jA'8<QQep!8YQ%S4!#C;-MQS4O3SS5eQS5!#C82i!#C8,S!$]C/;QS6O3SS7eQS!$]@0j!#C5/j!#C5CS8!s~/SQS8O3SS9eQS9!$w{5MO2SS:!#Ux+!$w{-S:O1SS;QRAO3SS!$]HCS:QS!4{e&S;!#CG'k!#CG'k!#CGN!$gy$!#CG+k!#CG+OO4QS!$]E&P:Q1RQP9!#C9$S!4hp%!s<,!#C9$S>Q5=QP:QS=!sB-!$w`&:QP:!$w`&:!#C9'!s=$!$w`F9!ss$!un$P9!#C95]O4QS>!#C6/OO2SS?!#X|-S?!#YF0IO2SS@!sH0@!#YF0o!#YF4o!#YF4oO2SSA!s0%!#C4/o!#C4-SA!#YF46!BBq$!#C-%C!#YF1C!#C'4E!#YF]R!5CP/R!5CP:6CO2!#YPJQ!#Uf+!4{$<60!2%k%!$]WG;!$5+2!#Z3]R!40Cd!84t%R!$2:3!s[?IfQ7;!#Yn,!5Djk!3l]$4O2QDb!ym&1_!9Tg$Q8Y!1{~3!23J=!$|B1FO2SS!;|J%SBQLYp+06=p+02bf@fOO!9p^$!#GY~!#GY@!#RH%c!#:@%MQQI!%NI,!s;%NQR=!|]%!#9U$q!~d$!#?2+f!B,G'p!$h'%SCf0!#:+'p!sj%SC!7}<35j!#9J-D!#8J-<QSDO3SSEeQS!4V//5k!#9J/k!#9JDF!s~/TQSFO3SSGeQSG!7}B/P!7Mk%SH!#^T$Q8<QSHp!;@U%SIp!#Og%SJQ2U!#=O+>!s>+KO1SSLO1SSMO2SSN!#:,'!sx%SJ!#4L$QSKO2SSOO2SSP!#7F-!#:,&!#9K-!s9&C{QSHQSH!#:@&HO2QSNQSP!7}=bSJQS!#qv&SJO2QSMQSOQ5!61VOSL!sZ'!#;dCQSKQS!$ry&SK!#;^$!7|P&!#=u1NO2SS!1cG%5l!#=u1QO1SSRQRsO3SS!1c=CSQQS!%:<&S!1c='5l!#=u'l!#=uNl!s'$!#=u+l!#=u+PO4QS!1c@866O2SSTO2SSUQ1RQS!1c@%S!1c@%!s<,!#>5%WQ5=QSUQSV!sB-!#>5%SUQS!1c@&S!1c@+!s=$!#>5EST!ss$!v-%!1c@53^O4QSW!#>5/PO2SS!1cC/SX!#>50JO2SSY!sH0Y!#>5+!|>&B!#=4%SSZ!5iC1S!6zS1!s7$SS[QS!6zO,QS!6zM/S!9T:2!t4&Cp!$Wr$O!%bp/62!#?]3!s9$!#?]06!wD$\!s0%!#?]-62!tI0\!#?]53O2SS]Q!#?`'F!#?`1F!#?`4H!#?`]!yr+DO2SS!2sq/S!2sq2SB!#r5M!#;f3@Q!8M,:!s+$QP!$MV>!#?PE!5{js!2-f'!1[bAiQ7;!sS,!5{QYLAQ!8MUU!$P5D!8MXD!$O$[@s!8L=M6!8#{,D`QBi!3Q\5!2@{~!2@{2Q8<!$75$SS!=%>+3QS!6@U-S!3|2$!6<C%DdQ!$vP$8O2Q!$v0'QVf5O2!2@s+Q6q!#>;%Ajf7!9G7%!2A't!#eT$R!#eT4IO2SS`!%lA&Q!#eT'[O2O!2}S$6@!sa%S`f?f@fB!8|z$c!2AG/!%lO~!%lO3!8$9:!uJ+!wX$fO2!#yb+Op!$Af&!#A~,<!s;&!#Z+%!8IQ/p!4yV%5kO2SSaQ2UQRTO1!#Ej-s!sM&!#kn'Sb!#Ew,3!t`04!t`&SSc!#E},rQSaQScO4g06A0!sz$!sw$QSbQSHf2f!:IV&S!$4x/QQSIO3SSdeQSd!#F^2m!#F^-e!#E^-?QSeO3SSfeQSf!#F^/n!#F^/n!#F^Dg!s~/WQSgO3SSheQSh!#B35QO2SSi!#A6%o!#B31iO1SSjQSAO3SSk!#B3CiQS!7Gl&Sj!#B3'o!#B3'o!#B3No!s'$!#B3+o!#B3+SO4QSk!#B389O2SS!x^$mQ1RQSl!#B3%!El[%!s<,!#B3%oQ5=QSmQSn!sB-!#B3&mQSm!#B3&m!#B3+mQSm!#B3Fl!ss$!v-%l!#B35aO4QSo!#B3/SO2SSp!#Ai/p!#B30MO2SSq!sH0q!#YB/!|o$!#@c13!#@4+]!s6%!#@V/3!#@V/]!#@V5!|1$!#@S&G!#@S1G!#@S4I!#@SfEO2SS!44F-QSr!#YB:GO2!#@]`!%7q2}Q@g!#Y@<!%6\D!%6/[D_!%6/G!4b3E!%5RD!#Ye5!sr9!2X`D!2XA,!uO:RFQIg!2qNk!#>bH6l!2W~,QD?!%5A,4!$dv'D=!%5/+OQD>!56}&1Pf6QL!585$QL9!5OCp!8?,76A!&'j-S!#>O4JO2SS!C,\$!#>L+\!#|z&SQSsp!%,J%2f!#|z%Sp!%YM%5e!2JM}!#t`H8i3b3KS!1rX$b!s;$Ni3c3KS!$69$!s~%N!sE,!s8%!s2'QQqQRzO6QR{QR|O6O?!$yY025fkQRZQP!#[Q$p+05nO7Q5LQ11f0O1Q11!+Nz%!xt$1f2O1!9#Z$!#@6&`!;P~$!s/%1O2O3SSt!#3R%!sI+!<cv%`f2f0!%<+'1f3O1!sA$!#DN%SSuQSt!sB&4O1!8Fj$!sB%g03XJ!$}d%3f0!:7_6i3d2b!$x#$di3e2b!1SV$!$8q$6!uJ5SupB113d!s+$!6:U$6f0Q1:QE`QL!5f{&E!4Dc+!#}g$E`O!#6D%QLeO2O3d!#CG%N!sM$;!sd%!3Au%!s4$1;!&Cu~!&Cu72;!&Cu4!D'@~!D'@S67p!%0:'p!%'=&!$}p,p!%]X,!#co%!&Cu'!+Ms$Svp+05hOMSSw!&K,+7|!se0!D'%$op!C_}%6!+O4+!#G0$xp!ChW&cp!&`,&[p!&tJ&Sp!DBU&!>'\&SvO2SSyQQhp+05!+Nv%5!FP5'!tp'hO2SSzO2SS!D}h&2U!uk$O1O2SS|!&JY/Qg!&JY%SS}!Cb'%Gp+01Cf~fzOOSS~fvf0frQ2dfn!&Jd+ST!&Fh%2Op,9VLA_CLOS!yL%!yIX!1=W0ST1p!D+?$!yJ~!yJR!yE23!yE7p+05l!#|_'!wK$T2p+05gOMST3!&QG5K!%bX$!se+!3yY$np!3y-%5!+_x+5jO2ST4p!&Qk3!&QY8!xQ&T2O2ST5QQ!st$!+_b%5!+_b25g!xq$T6!yG06!yG$T7!yG1!0Y@&ST8!yG&!&Rh&fyOOST9fuQE`fqQ!F9/0ST:Q8}Q2Dg06B!&6P$!xr39!xr$ST;O3Q2D!#4e0f0!#3K$!|}%S~fvQE`!zU4!zR&5g06C`!#5K-T;!yf%T3QT:!8'P&!yr~!yr|!ye&!uG'OOST<Q!w:9!8$?B!4;FB!=H]$!s$5ST=!s95>!8#~%T>O2O3ST?Q!8#y+!=Hh'SQ!sa$2!8#t$!8#l$<xO1ST@!8#5%T@!se%AO2STB!8#5%!uU$!z?&!4>Y7!uL'!=I$+!tc%!?;7'STDO2STE!zT4Q!7~X-T?O2ST!#sv%!7~X+`O2QTF!7~X2T?O!7~X?!u4$O4O2ST!5Ky%!7~X$!s^$TGO3d!7v'/T!$Ms&4!7~5&`!7~5+TAO3O3QTEQE{QE_QTD!vJ$!7gz&TD!7uZ$!{>&!y#'!ue4!8<x8!=M|$!vF'H!x6'H!wO%I!8J4;<z!x9,1FQ!?>W'9!#yx$9MO4STJ!>Tm;!3o`<fy!3s0/p!5W\%!s81j!3qb4T6!3o{45nO2STK!3pp8QjO2STL!t$2bO2!3tCB!sR+J!3u&0T4O!9l@122!3tJ-!s^+!>Nj4p!,d4$!3r{'!>#FD!s\'N!v:35oO2STM!v=47!v=6mO2!t#;5Y!sV&STN!t<,^!u08!3xX+O4QTL!u$>QT5!x:4f!x:68!t{51n!t{>X!s|4V!s|4f}!w#0O4!#3]5DQ!#3<+O2STO!#:g5P!#3<0IO2STQ!#3<1TEO2QTQ!#3<3I!#3<AJ!#3<'R!#3</IO1QTR!8Q6V!uz2z!vG4S!s84k!wW5S{!wW,TM!xI9Qh!sp4cO!|[MK!sd0QSxO!|[33O!|[7[O!zQ7CO!|[WO!u8360!v&6|!v&-K!sr;5Z!v+4_!tx8!4#I+O4!8QhAS!#5q4g!tn6!{N,!sN,o!sN+!~,/W!sd4f~O!|32vQTO!#BH4!#:L$!8IF&Qj!8IF$TS!s1$E!t6$!E&z,Q!+bi%TTO2STU!sK:!$2+$O2QTUQ:!s{$!8QR,!si&!8I:1TT!#Ek%:LO2STV!<u?%TVQTTQ:O!%Ru$!#dP$!?9w&!82A$T<QTPp,8join_gen!#BeOp!%P@-!&mS7gp+027!$Iv$9!sF$QE`!#IV4!#IAH!#I3%p!'&,%!#H?,fufqp+05Mf3f1f7f6fMfef5OaO4OBOBO8!#NJJT;O7STWp,4GRET!s8&2O!+pY2TW!#Gn,O7eO!+pz_T1!#Ur$!sv,QLe!36;+i3f4ENV!#\m$fi3g4REST!s4$gi3h6FRAMEC!s6$hi3i2FA!s2$ii3j5ROOM'!s5$ji3k4MOK!s4%ki3l4GZF!s4%li3m4LBS!s4%mi3n5STEP!s5%ni3o!t2%!s6%o!td%!x%$f]O6i3p4U!sb$013!&7Y$m!6P=11!6P=2i3q3b!48_%q!sS7!#\?$!sS'r4RES!s4$3r!sT'1!t%<s3RD!t%%s!t%+1!sS;t4API!sT%t!sTC!sL$n!szEu5LIVE!s{%u!t~+!sU<v5KE!w3$013v!tRHo!tREw4ENV!sz%w!sTEx4FRM!sT%x!sTEy1E!sQ$y!uRC!sL$6!sw7!xN/!sL$H!sLHI!sLCi3z3t6!u@%z!sSE{3t5!sS%{!sSE|3t4!sS%|!sSE}3t3!sS%}!sSE~3a7!sS%~!sSD403a!uW%40!sSE13a!uW%41!sSE23a!uW%42!sSE33a!uW%43!sSE43a2!sS%4!sSE53a1!sS%5!y'H!sLDi463t!tN&!zLDi473t!tN&7!sSE83t!4Fo$48!sS=i494POST!sN$!2hS$G!s+$7i4:3str!s?$:i4;2r!ss%;!ss%i4<1p!2XO$4<!sx'2!Gr;&JO:i4=5ROOMSpB214!$/e$Ni4>3CLA!s9$>i4?4ENV1!s4$?i4@4ENV!sB%@i4A3MU!sA%Ai4B4GZF!s4%B!#:nV!4TLVXp+03!G]b'+03_QF]QFlO7eO;i4C5L!#;3&4Ci4D2RB!s2$D!s+%i4E3SZV!s3$Ei4F3cel!s3$Fi4G2UC!s2$Gi4H4LD!sl&Hi4I1!uv%IO4OBi4J3sfE!s7$JOB!;j-$3gp!#r1+gi4K3!se'K!s?'0!sK$014K!xf'!#5\6!wU%L3FRC!sS$Li4M3FRP!s3$M!s`EN3FR!xJ%!CZt$!;'6/n0112O01!<4L'1!sJ-O!u@&_i4O2!u3&Oi4P2WM!s2$Pi4Q2MU!s2$Qi4R3zhI!s3$Ri4S3dS!vZ%Si4T9diet_hul!vy%Ti4U3dHd!s3$Ui4V3dH!s@%Vi4W3dHa!s3$Wi4X3zh!tG%Xi4Y4zhS!uN$4Yi4Z4zhL!s4%Zi4[2CH!s2$[i4\2M!tV%\i4]2H!x]%]i4^3zh!s3%^i4_3zh!v5%_i4`3zhL!s3$`i4a2FR!s2$aOBQ8<Q<RQ8A!3QA/<FQ53Q<;Q!>>}$!>>'$!>;q$<gQ!>;CI<jQ!>:I7!&Ug,<m!&UZE39Q<mf<f\f]!#Fq'[!;aT~O2O6!y0%4!DOW&<!%L|$!$8$'7vQ;v!$7T$TX!$?>'0QTXO3STYeQTY!$7Q-2`!$7Q-2`!$7QCT!6l]+HQTZO3ST[eQT[!$51%8rQ1RQ8!CQW%T!Cf7%!s<,!$4q$T]Q5=Q8rQT\!sB-!$4q%8rQ8!CQW&8!CQW+!s=$!$4qE8q!ss$!uY$8!CQW3QO4QT]Q5f!2wO%Q6n!$1S-f5!$2c]=a!$2V-=a!$2V1>7!$2L]!$2I48N!$dcB!;[J$!&B[/4Q6<O!%r\E!3qCD!$K%V!6HF$!4M6M!:mEO!6H@[Ae!$K#;xQAg!tJ0!6D++!3ri_B!$2`<Ih!$2A%7E!$'z$P!Cp+'!&@R$A!6|@$f8Q1OQAi!%pJ&OQ6lQ1Rf4!|s&!$2FW!$2@4fV!$2=,2nfVO2Q=zfVQ=w!s7%?f<fPfTfU!9J'/!#5Oui4b2!>IN$4bQ;YQ53Q;!&pQ/2^!#4z/^!#4zD!6y$+FQT^O3ST_eST`QT!&n-0;pO2STaQ1RQ;p!#50%!9Oe%!s<,!#50%cQ5=QTaQTb!sB-!#50%TaQTa!#50%Ta!#50'!s=$!#50E;p!ss$!ug$;p!#502OO4STdQTcQ5fQ<!@Ba%Te!u9&<\!#4<1!$IV&2!&t],!#4N5STf!#5UK!;jU%T!&o0&=]!tB2=!<EH6STh!#<y51!4Zz~!4Zz8!=Bu0KQK8O3STi!#4[GTi!6P51!&~#L!$J'%_f!5?9$STj!$<-$Tj!~#3!CbE'lp!CY/%B!|~uO2O6Q;b!|l$KQ!{r%!ym%TeQ!x{JTgQ!xC8!#B>-k!#B>F6Q<kf<fYfZp!$2k&X!#B>x!#B8-!s-5OB!'V04!?j#&:gf0O7f0i4c2H!#J9$cpB013G!tx%4O!s+$!%Mx$N!sF$!5f/$U!#QVDd3ST!s3$4d!#K4AJi4e3AL2!sS$ei4f3AL1!s3$f!s`+0!s`9!s+$!#aN$Ri4g3!Ch;%4g!s+$P!s+$Q!s+$\!uF%i4h4STK!#Iw$hi4i3LO!s3%i!sG'j3SP!#I@$ji4k4L_cw!t[$ki4l6L_csep!s6$l!uz+!#aG:4m7L_above!sW$!#b{D4n7L_fmono!sW$n!sWEo5L_f!#Tu%o!sUEp7L_frefl!sW$p!sWEq4L_!sT&q!sTEr5L_po!v=%r!sUEs6L_push!sV$!#daD4t5L_own!sU$!#dbCi4u6L_perm!sV$u!sVEv5L_!xK'!#d=Ci4w5L_stk!sU$!#cpD4x4L_mi!sT$!#cp?!#T,$y3SPB!sS$yi4z3ALG!s3$z!vsE{2LO!sR${!tbE|4DLE!~6%|!sTE}3D!t%&}!sSE~4DPOS!sT$~!sTD503CLIpB015!#b9'!#i,;514DRN!v-$51!t%E24DATA!sT$2!sTE35CELL!u-$53!sUE43AP!u-%4!sSE53MOK!sS$5!sSE63GZF!sS$6!sSE73ENV!sS$7!v]E84FACC!sT$8!t%E94ENV!s4$59!zuD5:3HSZ!sS$:i5;4ROOM!s4$;i5<3FR!s3%<i5=2HW!s2$=i5>4RD!v6&>i5?6GZGET!wH%?i5@4ZRI!sD%@i5A4ZRD!s4%Ai5B2fc!s2$Bi5C1!vL%!uO$3J!s+$!sO$3L!s+$Mi5D4s11v!sL$Di5E3s4!s3%Ei5F3s3!s3%!sl$3!#_M$!'+$$P!s+$Q!s+$R!s+$T!s+$U!s+$!w=$3!uC$3Xi5G2ra!sn$Gi5H2sz!s2$Hi5I4rest!s4$Ii5J3pre!s3$Ji5K2dp!s2$Ki5L4fil!s@%!u,$2Pi5M4rsa!tk%!v^$3Zi5N2g!sZ%!tw%^!s+$Y!sX$5i5O1s!sC$Oi5P3m!x:%5Pi5Q4s0!tS&!uE$2ui5R1k!s7$Ro").
Qed.

(** Case 8, gzgets(file, cell, sz): [sz] the operand byte, or 8; the cell is never initialized. *)
Lemma case8_rd :
  zrd_keep_law psegs addr zrd dblocks -> zri_keep_law psegs addr zri iblocks ->
  gzgets_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    client rd_eof ->
  case_stmt_rd 8.
Proof.
  intros ZRDK ZRIK GZGETS.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    RDOK HK HB HW FRM ROOM.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & DATA & DRNG & _ & DPOS & DLO & DLEN & _).
  change (wz (jt 8)) with (wz 93288).
  eapply implM_evt; [| intros ms' HP; exact HP].
  destruct d' as [|e d2].
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op].
    change (zlen (@nil Z)) with 0.
    run_until 0x16de4. apply evt_done.
    replace (dp + zlen [b] - 0) with (dp + zlen [b]) by lia.
    eapply (c8_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b] [] 8); try assumption; lia.
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op].
    pose proof (rd_op1 _ _ _ _ _ DATA) as RD1.
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as ER. cbv beta in ER.
    assert (ZL : zlen (b :: e :: d2) = zlen d2 + 2) by (rewrite !zlen_cons1; lia).
    assert (ZL0 : 0 <= zlen d2) by (unfold zlen; lia).
    assert (ZL1 : zlen (e :: d2) = zlen d2 + 1) by apply zlen_cons1.
    step. if_cases K; zify_cond K; try (exfalso; rewrite ?unsigned_lit in K by lia; lia).
    run_until 0x16de4. apply evt_done.
    rewrite (zxb_wz e) by lia.
    replace (zlen (b :: e :: d2) + -2) with (zlen d2) by lia.
    assert (DP2 : dp + zlen (b :: e :: d2) - zlen d2 = dp + zlen [b; e])
      by (rewrite ZL; change (zlen [b; e]) with 2; lia).
    rewrite DP2.
    eapply (c8_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; e] d2 e); try assumption; lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* Case 19's stack probe: up to 16 pages                                      *)
(* ------------------------------------------------------------------------- *)

(** Free stack takes a store. *)
Lemma stk_store_ok : forall m lo hi A, stk psegs m lo hi -> lo <= A -> A + 8 <= hi ->
  store_ok psegs m (wa A) 8 = true.
Proof.
  intros m lo hi A (H1 & H2 & H) HA HB.
  replace A with (lo + (A - lo)) by lia.
  apply (wr_at_store_ok psegs m lo (hi - lo) (A - lo) 8); [| lia | cbn; lia].
  split; [lia|]. split; [lia|]. intros i Hi. destruct (H (lo + i) ltac:(lia)) as [Hw _]. exact Hw.
Qed.

(** The loop at 0x16e40 (sp -= 4096; sd zero, 0(sp); while a0 < sp): from the [i]-th page, it leaves at 0x16e4c
    within [S n] more pages once the target [T] (a0) is at most that deep, each page's store in the free stack. *)
Lemma probe_loop : forall (n i : nat) (P : machine_state -> Prop) (m0 m : mem) (lo S0 T : Z)
    (ra gp tp t0 t1 t2 s0v s1v a1 a2 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  0 <= lo -> S0 < 2 ^ 63 -> lo <= S0 - 4096 * Z.of_nat (i + S n) -> S0 - 4096 * Z.of_nat (i + S n) <= T ->
  T <= S0 - 4096 * Z.of_nat i ->
  stk psegs m lo S0 -> mem_inv psegs m -> munch [(lo, S0)] m0 m -> wmono psegs m0 m ->
  (forall (i' : nat) (m' : mem), (i < i')%nat -> S0 - 4096 * Z.of_nat i' <= T -> lo <= S0 - 4096 * Z.of_nat i' ->
     stk psegs m' lo S0 -> mem_inv psegs m' -> munch [(lo, S0)] m0 m' -> wmono psegs m0 m' ->
     evt psegs P (MS (mkR ra (wz (S0 - 4096 * Z.of_nat i')) gp tp t0 t1 t2 s0v s1v (wz T) a1 a2 (wz 4096) a4 a5 a6 a7
                          s2v s3v s4v s5v s11v s6v s7v s9v s8v s10v t3 t4 t5 t6)
                     F (wz 0x16f34) fc None m' (seg_rom psegs))) ->
  evt psegs P (MS (mkR ra (wz (S0 - 4096 * Z.of_nat i)) gp tp t0 t1 t2 s0v s1v (wz T) a1 a2 (wz 4096) a4 a5 a6 a7
                       s2v s3v s4v s5v s11v s6v s7v s9v s8v s10v t3 t4 t5 t6)
                  F (wz 0x16f28) fc None m (seg_rom psegs)).
Proof.
  induction n as [|n IH]; intros i P m0 m lo S0 T ra gp tp t0 t1 t2 s0v s1v a1 a2 a4 a5 a6 a7 s2v s3v s4v s5v s6v
    s7v s8v s9v s10v s11v t3 t4 t5 t6 F fc HLO HS0 HROOM HEXIT HT ST MI MU WM K;
    (* one page: sp -= 4096, the probe's store, the test *)
    (step;
     rewrite (unsigned_lit (S0 - 4096 * Z.of_nat i)) by lia;
     replace (S0 - 4096 * Z.of_nat i - 4096) with (S0 - 4096 * Z.of_nat (S i)) by lia;
     assert (HA1 : lo <= S0 - 4096 * Z.of_nat (S i)) by lia;
     assert (HA2 : S0 - 4096 * Z.of_nat (S i) + 8 <= S0) by lia;
     assert (HA0 : S0 - 4096 * Z.of_nat (S i) < S0 - 4096 * Z.of_nat i) by lia;
     remember (S0 - 4096 * Z.of_nat (S i)) as A eqn:EA;
     pose proof (stk_store_ok m lo S0 A ST HA1 HA2) as SOK;
     step;
     lazymatch goal with |- context [Z_to_le_bytes 8 ?z] =>
       change (Z_to_le_bytes 8 z) with (le8 (Z_to_bv 64 z)) end;
     store_done;
     step;
     assert (TS : bv_signed (wz T) = T) by (rewrite <- (gzw_small T) by lia; apply gzw_signed; lia);
     assert (AS : bv_signed (wz A) = A) by (rewrite <- (gzw_small A) by lia; apply gzw_signed; lia);
     if_cases K2; zify_cond K2; rewrite ?TS, ?AS in K2).
  - (* the last page: the loop cannot go on *)
    exfalso. lia.
  - subst A. apply K; try assumption; lia.
  - (* another page *)
    subst A.
    apply (IH (S i) P m0 _ lo S0 T); try assumption; try lia.
    intros i' m' Hi' HT' HL' ST' MI' MU' WM'. apply K; try assumption; lia.
  - subst A. apply K; try assumption; lia.
Qed.

(** The loop from the stack pointer it starts at. *)
Lemma probe_loop0 : forall (n : nat) (P : machine_state -> Prop) (m : mem) (lo S0 T : Z)
    (ra gp tp t0 t1 t2 s0v s1v a1 a2 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  0 <= lo -> S0 < 2 ^ 63 -> lo <= S0 - 4096 * Z.of_nat (S n) -> S0 - 4096 * Z.of_nat (S n) <= T -> T <= S0 ->
  stk psegs m lo S0 -> mem_inv psegs m ->
  (forall (i' : nat) (m' : mem), (0 < i')%nat -> S0 - 4096 * Z.of_nat i' <= T -> lo <= S0 - 4096 * Z.of_nat i' ->
     stk psegs m' lo S0 -> mem_inv psegs m' -> munch [(lo, S0)] m m' -> wmono psegs m m' ->
     evt psegs P (MS (mkR ra (wz (S0 - 4096 * Z.of_nat i')) gp tp t0 t1 t2 s0v s1v (wz T) a1 a2 (wz 4096) a4 a5 a6 a7
                          s2v s3v s4v s5v s11v s6v s7v s9v s8v s10v t3 t4 t5 t6)
                     F (wz 0x16f34) fc None m' (seg_rom psegs))) ->
  evt psegs P (MS (mkR ra (wz S0) gp tp t0 t1 t2 s0v s1v (wz T) a1 a2 (wz 4096) a4 a5 a6 a7
                       s2v s3v s4v s5v s11v s6v s7v s9v s8v s10v t3 t4 t5 t6)
                  F (wz 0x16f28) fc None m (seg_rom psegs)).
Proof.
  intros until fc. intros HLO HS0 HROOM HEXIT HT ST MI K.
  replace (wz S0) with (wz (S0 - 4096 * Z.of_nat 0)) by (f_equal; lia).
  apply (probe_loop n 0 P m m lo S0 T); try assumption; try lia.
  - apply munch_refl.
  - apply wmono_refl.
Qed.

(** Case 19's cell size: [(len + 15) & -16], [len] rounded up to 16. *)
Lemma land16 : forall len, 0 <= len < 2 ^ 63 ->
  len <= Z.land (len + 15) 18446744073709551600 <= len + 15
  /\ Z.land (len + 15) 18446744073709551600 mod 16 = 0.
Proof.
  intros len H.
  assert (E : Z.land (len + 15) 18446744073709551600 = (len + 15) / 16 * 16).
  { change 18446744073709551600 with (Z.land (Z.lnot (Z.ones 4)) (Z.ones 64)).
    rewrite (Z.land_comm (Z.lnot (Z.ones 4)) (Z.ones 64)), Z.land_assoc, Z.land_ones by lia.
    rewrite Z.mod_small by lia.
    rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia.
    rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. reflexivity. }
  rewrite E. split; [Z.div_mod_to_equations; lia | apply Z.mod_mul; lia].
Qed.

(** Step to the next branch. *)
Ltac run_to_br :=
  repeat lazymatch goal with
  | |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => fail
  | _ => step
  end.

(** snez (sltu from x0) of a small value: 0 exactly at 0; case 19's test of its two factors. *)
Lemma sltu0 : forall v, 0 <= v < 2 ^ 64 -> bv_unsigned (v_sltu (wz 0) (wz v)) = if v =? 0 then 0 else 1.
Proof.
  intros v Hv. unfold v_sltu, c_ltu, bv_ltu. rewrite (unsigned_lit v) by lia.
  replace (bv_unsigned (wz 0)) with 0 by reflexivity.
  destruct (Z.ltb_spec 0 v); destruct (Z.eqb_spec v 0); try lia; vm_compute; reflexivity.
Qed.

Lemma snez2 : forall a b, 0 <= a < 2 ^ 64 -> 0 <= b < 2 ^ 64 ->
  negb (bv_eqb (wz (Z.land (bv_unsigned (v_sltu (wz 0) (wz a))) (bv_unsigned (v_sltu (wz 0) (wz b))))) (wz 0))
  = negb ((a =? 0) || (b =? 0)).
Proof.
  intros a b Ha Hb. rewrite (sltu0 a Ha), (sltu0 b Hb).
  destruct (a =? 0), (b =? 0); vm_compute; reflexivity.
Qed.

(** Case 19 from 0x16f10 on this build (mv s3, sp; mul a0, a2, a1; addi a0, a0, 16; andi a0, a0, -16): the
    model's VLA size [len1 = vsz_fread sz n] ([sz * n], or 1 for a zero factor, harness patch 01); the build's cell
    of [(sz * n + 16) & -16] bytes (at least [sz * n + 1], so it holds the model's [len1]; its first [sz * n] never
    initialized), the stack probe over up to 16 pages (hworld's margin of 2^17 covers it), gzfread into the cell,
    the cell's end; the result is dropped. *)
Lemma c19_tail : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre rest : list Z) sz n
    (ra t0 t1 t2 a0 a3 a4 a5 a6 a7 s3v s4v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  zrd_keep_law psegs addr zrd dblocks -> zri_keep_law psegs addr zri iblocks ->
  gzfread_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    client rd_eof ->
  rd_ok rd_eof r s ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) -> frm0 fc ->
  croom k r -> 0 <= sz < 256 -> 0 <= n < 256 ->
  implM psegs (gbind gops (h_vla_open hops (VNone (vsz_fread sz n)))
                 (fun _ => gbind gops (gzfread gops gfuel sz n r)
                             (fun x => match x with (f, _, _) =>
                                         gbind gops (h_vla_close hops) (fun _ => gret gops (f, false)) end)))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest)
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0 (wz sz) (wz n) a3 a4 a5 a6 a7
             (wz (dp + zlen pre)) s3v s4v (wz 26) s11v (wz (zlen rest)) (wz (Z.of_nat k))
             (wz 79) (wz (bv_unsigned sp0 + -144)) (wz 67464) t3 t4 t5 t6)
        F (wz 0x16f10) fc None m (seg_rom psegs)).
Proof.
  intros until fc. intros ZRDK ZRIK GZFREAD RDOK HW FRM ROOM HSZ HN.
  pose proof HW as (ENV0 & FACC & ENV & GZF & MOK & API & CELLS & DATA & DRNG & CLI & DPOS & DLO & DLEN & LO & ALG
                    & SPB).
  pose proof LAWS as (L_mi & L_stk & L_sep & L_perm & L_own & L_push & L_pop & L_fl & L_frefl & L_ftr & L_fmono
                      & L_above & L_csep & L_cw).
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR.
  pose proof (L_stk _ _ _ _ _ _ _ ENV) as ST.
  pose proof (stk_lo_nonneg _ _ _ _ ST) as LO0.
  pose proof (STK FGzfread) as STK0.
  rewrite unsigned_lit in ST by lia.
  pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
  remember (sz * n) as len eqn:ELEN.
  assert (LEN : 0 <= len <= 65025) by (subst len; nia).
  pose (len1 := vsz_fread sz n).
  assert (LEN1 : len <= len1 <= len + 1 /\ 1 <= len1 <= 65025)
    by (unfold len1, vsz_fread; destruct (Z.eqb_spec sz 0), (Z.eqb_spec n 0); cbn [orb]; subst len; nia).
  destruct (land16 (len + 1) ltac:(lia)) as (AL1 & AL2).
  replace (len + 1 + 15) with (len + 16) in AL1, AL2 by lia.
  clear DATA CELLS.
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 6 step.
  try rewrite (unsigned_lit n) by lia.
  try rewrite (unsigned_lit sz) by lia.
  try rewrite (unsigned_lit (n * sz)) by nia.
  try rewrite (Z.mod_small (n * sz)) by nia.
  try rewrite (Z.mul_comm n sz).
  try rewrite <- ELEN.
  try rewrite (unsigned_lit (len + 16)) by lia.
  set (al := Z.land (len + 16) 18446744073709551600) in *.
  try rewrite (unsigned_lit al) by lia.
  try rewrite (unsigned_lit (bv_unsigned sp0 + -160)) by lia.
  (* the probe: up to 16 pages below the harness's frame *)
  apply (probe_loop0 15 _ m lo (bv_unsigned sp0 + -160) (bv_unsigned sp0 + -160 - al)); try assumption; try lia.
  intros i' m' Hi' HT' HL' ST' MI' MU' WM'.
  do 3 step. apply evt_done.
  set (A := bv_unsigned sp0 + -160 - al) in *.
  (* the cell and its slack up to the harness's frame, carved from the free stack the probe leaves *)
  destruct (stk_carve psegs m' lo (bv_unsigned sp0 + -160) (Z.to_nat al) ST' ltac:(lia)) as (STL & junk & FR).
  replace (bv_unsigned sp0 + -160 - Z.of_nat (Z.to_nat al)) with A in STL, FR by (subst A; lia).
  pose proof (rw_cells_split_CB psegs m' A [] (Z.to_nat al) junk [] [Z.to_nat len; Z.to_nat (al - len)] FR
                ltac:(cbn [sum_nat]; lia)) as FRS.
  clear FR. cbn [app mk_CB_cells] in FRS.
  lazymatch type of FRS with rw_cells _ ?mm _ (?c2 :: ?c3 :: []) =>
    pose proof (rw_cells_app_elim mm _ [c2] [c3] FRS) as [DST REST]; clear FRS
  end.
  cbn [cells_size csize Nat.add] in DST, REST.
  replace (A + Z.of_nat (Z.to_nat len + 0)) with (A + len) in REST by lia.
  pose proof (rw_cells_CB_len _ _ _ _ DST) as LDST.
  lazymatch type of DST with rw_cells _ ?mm _ [CB _ ?jc] =>
    pose proof (u8arr_of_rw_cells psegs mm A _ _ DST) as UC; set (cel := jc) in *
  end.
  (* the model learns the cell's bytes (whatever the stack held): [vsz_fread sz n] of them (harness patch 01),
     the call's [sz * n] and, for a zero factor, the slack's first *)
  assert (VL : vsz_fread sz n = len1) by reflexivity.
  pose proof (rw_cells_bytes_at _ _ _ _ REST) as RB. cbn [cells_bytes cbytes] in RB. rewrite app_nil_r in RB.
  pose proof (rw_cells_CB_len _ _ _ _ REST) as LREST.
  lazymatch type of RB with bytes_at _ _ _ ?jr =>
    eapply (VLA_OPEN _ _ _ _ _ _ A (map bv_unsigned (firstn (Z.to_nat len1) (cel ++ jr))));
      [ apply vla_none_bytes; [exact (proj1 UC) | rewrite LDST, Z2Nat.id by lia; exact RB]
      | split; [cbv beta iota; unfold zlen; rewrite length_map, length_firstn, length_app, LDST, LREST, VL; lia
               | apply unsigned_bytes_range] | ]
  end.
  clear RB LREST.
  cbv beta.
  (* env at the cell's stack pointer, the harness's frame still env's, and the handle untouched by the probe *)
  pose proof (gzf_local c s m m' file r sp0 tp lo ZRDK ZRIK ENV GZF API MU' WM' ltac:(lia)) as GZF1.
  assert (MU1 : munch ((lo, bv_unsigned (wz (bv_unsigned sp0 + -160))) :: fp_of addr (owned r)) m m')
    by (rewrite unsigned_lit by lia; apply (munch_weaken [(lo, bv_unsigned sp0 + -160)]);
        [intros ? [Hx _]; split; [exact Hx | exact I] | assumption]).
  pose proof (L_push _ _ _ _ _ _ (wz A) _ _ ENV ltac:(rewrite !unsigned_lit by lia; lia) MU1 WM' MI') as ENVA.
  pose proof (proj1 (L_own _ _ _ _ _ _ _ _ ENV MU1 WM' MI')) as ENV1.
  pose proof (L_cframe _ _ _ _ _ (wz A) _ _ A len ENV1 ltac:(rewrite unsigned_lit by lia; lia)
                ltac:(rewrite unsigned_lit by lia; lia) ltac:(rewrite unsigned_lit by lia; lia)) as CLA.
  pose proof (gz_room_mono r (Z.of_nat k * 2 ^ 61 + 2 ^ 32) len
                ltac:(assert (0 <= 2 ^ 61) by (apply Z.pow_nonneg; lia); nia) (proj1 ROOM)) as ROOMS.
  pose proof (GZFREAD r file A sz n ltac:(lia) ltac:(lia) ltac:(nia) API ltac:(rewrite <- ELEN; exact ROOMS))
    as GC.
  rewrite <- ELEN in GC.
  eapply igb.
  { eapply GC.
    - exact ENVA.
    - split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
      split; [split; [exact GZF1 | reflexivity] |]. split; [| exact RDOK].
      split; [lia |]. split; [lia |]. split; [exact CLA |]. exists cel. split; [lia | exact UC].
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. Z.div_mod_to_equations. lia.
    - exact FRM. }
  intros [[r' rr] byts] s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m'' & E & FRM' & ENV' & FRAME' & KEEP' & ((RES' & RNG' & STEP' & API') & RD' & BYT & (bs' & LBS'
                    & UBS'))).
  subst ms'. cbn [fst snd] in ENV', RES', RNG', STEP', API', RD'.
  pose proof (gzf_after _ _ _ _ _ _ (r', rr) _ _ GZF1 RES' STEP') as GZF'. cbn [fst] in GZF'.
  pose proof (mode_after _ _ _ _ _ _ _ _ GZF1 GZF' STEP' MOK) as MOK'.
  pose proof (hroom_after _ _ _ _ _ _ _ _ _ GZF1 GZF' STEP' ltac:(lia) ROOM) as ROOM'.
  (* the frame since the case's start; env back at the harness's stack pointer once the cell is popped *)
  pose proof (L_fl c s m m' (wz (bv_unsigned sp0 + -160)) [] lo ltac:(rewrite unsigned_lit by lia; exact MU') WM' ltac:(do 3 eexists; split; [eassumption| lia]))
    as FA.
  pose proof (L_ftr _ _ _ _ _ _ _ _ _ FA
                (L_fdrop _ _ _ _ _ _ [(A, A + len)]
                   (L_fmono _ _ _ _ _ (wz (bv_unsigned sp0 + -160)) _ _ _ FRAME'
                      ltac:(rewrite !unsigned_lit by lia; lia) ltac:(intros ? Hxx; exact Hxx))
                   ltac:(exists s0st, m00, [], sp0, tp, lo; split; [exact ENV0 | apply Forall_cons;
                           [cbn [fst snd]; rewrite unsigned_lit by lia; lia | apply Forall_nil]])))
    as FRAMEC.
  apply (frame_carryX _ _ _ _ _ _ _ _ _ FRAME') in REST;
    [| rewrite unsigned_lit by lia; lia | intros x Hx; cbn [outside]; split; [lia | exact I]].
  assert (ENV2 : env c s' m'' (owned r') (wz (bv_unsigned sp0 + -160)) tp lo).
  { eapply L_pop; [exact ENV' | exact ENV | rewrite !unsigned_lit by lia; lia |].
    rewrite !unsigned_lit by lia.
    pose proof (stk_of_rw_cells _ _ _ _ (rw_cells_of_u8arr psegs _ _ _ UBS')) as KS1.
    pose proof (stk_of_rw_cells _ _ _ _ REST) as KS2.
    cbn [cells_size csize Nat.add] in KS1, KS2. rewrite Nat.add_0_r in KS1, KS2.
    replace (A + Z.of_nat (length bs')) with (A + len) in KS1 by lia.
    replace (A + len + Z.of_nat (Z.to_nat (al - len))) with (bv_unsigned sp0 + -160) in KS2 by (subst A; lia).
    apply (stk_merge psegs _ _ (A + len) _ KS1 KS2). lia. }
  (* the cell's end, then the join *)
  replace (ret_pc (wz 94016)) with (wz 94016) by (apply bv_eq; vm_compute; reflexivity).
  cbv beta iota. apply VLA_CLOSE. cbv beta. rewrite GRET. apply implM_ret.
  run_until 94020. apply evt_done.
  eapply (join_gen k c s0st m00 lo sp0 gp tp rsav s m r file dp pre rest s' m'' r' file);
    [exact HW | exact FRAMEC | exact ENV2 | exact GZF' | exact MOK' | exact API' | exact FRM' | exact ROOM'].
Qed.

(** [c19_tail] with a0 (the VLA's size [len1]) named: on this build a0 is overwritten at once
    (mul a0, a2, a1), so this is [c19_tail] at a0 = [len1]. *)
Lemma c19_body : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre rest : list Z) sz n
    len1 (ra t0 t1 t2 a3 a4 a5 a6 a7 s3v s4v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  zrd_keep_law psegs addr zrd dblocks -> zri_keep_law psegs addr zri iblocks ->
  gzfread_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    client rd_eof ->
  rd_ok rd_eof r s ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) -> frm0 fc ->
  croom k r -> 0 <= sz < 256 -> 0 <= n < 256 -> len1 = (if (sz =? 0) || (n =? 0) then 1 else sz * n) ->
  implM psegs (gbind gops (h_vla_open hops (VNone (vsz_fread sz n)))
                 (fun _ => gbind gops (gzfread gops gfuel sz n r)
                             (fun x => match x with (f, _, _) =>
                                         gbind gops (h_vla_close hops) (fun _ => gret gops (f, false)) end)))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest)
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) (wz len1) (wz sz) (wz n) a3 a4 a5 a6 a7
             (wz (dp + zlen pre)) s3v s4v (wz 26) s11v (wz (zlen rest)) (wz (Z.of_nat k))
             (wz 79) (wz (bv_unsigned sp0 + -144)) (wz 67464) t3 t4 t5 t6)
        F (wz 0x16f10) fc None m (seg_rom psegs)).
Proof.
  intros until fc. intros ZRDK ZRIK GZFREAD RDOK HW FRM ROOM HSZ HN HL1.
  exact (c19_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp pre rest sz n ra t0 t1 t2 (wz len1) a3 a4 a5 a6 a7
           s3v s4v s11v t3 t4 t5 t6 F fc ZRDK ZRIK GZFREAD RDOK HW FRM ROOM HSZ HN).
Qed.

(** Case 19, gzfread(cell, sz, n, file): [sz] and [n] the operand bytes, each 8 when missing; the cell of
    [sz * n] bytes is never initialized. *)
Lemma case19_rd :
  zrd_keep_law psegs addr zrd dblocks -> zri_keep_law psegs addr zri iblocks ->
  gzfread_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    client rd_eof ->
  case_stmt_rd 19.
Proof.
  ltac2:(KReplay.run1z (kr_t_HarnessCaseR ()) [] "#1J$p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p'2p'3g03\Rg001QS10p,3ptrp,2DSp,4addrp,3zrdp,7dblocksO6g03^4Q!sR-I!sR0ip,7i!sR,6E;!sR$2St!t'0!s\$2Clp,4gopsp,5gfuelg002gp,8stack_of!tT2!t-%5d_tinp,6d_toutp,5i!s7&i!s7&!t|'!tZ,p,3envp,5framep,6clientp,6rd_eofOGg004DS11!te&2Stg004cS12g005FS13g005dS14Q!s%1g006IS15O1O1S16O1S17O1S18O1S19O1S1:O1S1;O1S1<g006nS1=Q12Q13Q!sP%>O1S1?O1S1@pB1000S1A!tP$Q1Ag007PS1BQ1<!s%%g007nS1CQ1<O1Q1=g008N!vz3O3O1S1DQ1B!s%'CQ1BO1!sl+!s%Mg009eQ!ut$:QS1E!uk$!uc&FO1S1GQ1<O2!uG'!ug$HO1S1Ig03a<!xi:!w=&fGfNO7g00;6S1JfSg00;PS1Kg00;oS1LO1O2g00<NS1MQ1Bg00<hS1NfFg00=HS1O!t\$E!s+'!te&PO1S1Q!s2%RO2Q1O!sD$EQ!wd%SO1S1TO1S1UO3g00=fS1V!za@!zB%8GZ_STACK!zM|fTfSfRfOfNfLfKfQfPfJfIfHg00?CS1WQ1BfGfFO3S1XOOg00?cf4O1g00A5!u23fWfLO5f2Q!uR~!uRPWfVfUfRfQ!uV$TfSfMfLfKQ!uM%JfIO3S1Y!uM$BQS1Z!sn%fXfWfVg00BlS1[g00CLS1\!uC%Q1BO2O1S1]fRfPfSO7Q1Z!tG'!s_$UfVfTfRQ1[Q1\!{q%!sX%^!sR&!t1&UfTg00ClS1_!vF5!uY5fNO6g00EGS1`Q1;g00EmS1ag00FJS1bQ1;fRO2S1cg00G4S1d!#391Q!|H%eO1S1fO1!s$%S1gO2O2S1h!uB+g00GRS1i!#6A<!#5uifUfTfMfNOB!tD%HkS1j!yh4NO4!sE%JHS1k!sE=KdS1lfTfRfOO3!s9%MAS1mQ10fTfLg00NXS1n!xh&KfJO3S1oO1!sf'P0S1p!#4g&!s7$QS1qg00PmS1rf0O2S1sg00QKS1tf0Q!~e&4Q1:!vg%uO1S1v!vl%wi201xpB0120S1xQ1o!tb$!zV,XfUQ1h!te$QgS1y!tD$oO2S1zO5Q1ZQ1tQ1rfLO2!s3$qQ1afLQ1zO2fS!s:&tQ1zg00S<S1{!t\'!#4:%|!#4+,E!#4S-}!s,%~O1S20O2S21!t/-Q1afS!}L-!#4s%4!s%=u!su$22!s,%3!yk'!s5%4O2Q1c!t-&M!uW$NQ1c!sz$8O1S25O2Q1rO3!tL$cQ1{Q!u/3FO1S26O1S27!s|$2S28O2!s$?g00SYS29!#:h%0!}8$Dg00U0S2:O2S2;g00UPS2<g00VmS2=!sQ$O1!{M6!#>c$4h!#>j,fOg00X@S2>g00X]S2?!#;+&g00Z8S2@Q1UfKO2S2AO3O9fVg00[YS2B!#5f~!#5fLZfYfXfW!#8B%QfPg00]7S2CQ1afMQ!zG&!|1$LfKO3S2DO2S2EO2!sB%g00]TS2FQ!uo,Q2AO3S2GO2O2Q2GOMg00^1S2Hg00_ES2IfJQ1`Q1;!yy$bQ1;fSO2S2JQ!#4&$!tV$IfHfGfS!sO%fNO2fFfEfDfCfBfAf@f?!si+fM!y:$5O1!t?$!sW%MO2f>!sI'RO2S2K!s4&!u1%!s?%y!~X$O2S2L!s;'g00`YS2MfZO1!sO,!zB+TO1S2N!z:'O!u>,2JQ!#6_2SO1S2P!{f,Q!tn,!|V1E!s21!s%+9!|N/!s$02S2Rf=f<f;f:OOf9!u2+a9Q1U!sG%Sf8g00bRS2TQ1<O1S2UfUg00c4S2VQ10O1O7O7f0!#9u%!xw$Q1]fTfRfU!#:c0[fZfXfYfWfUQ!#:S0[fXfWQ!#:NIQO6!xg3UO2S2W!xg&S2XfSfV!t-$Q!#9f~!#9f&XfWfPfQOB!t?$!#9a4QO4!s@$k!s@<lfWfUfRO3!s4$mQ10fWfOQ!#9M'NfMO3S2Y!#9M%Q!#9H%xQ2Y!#8O1[fXQ2XfO!}%&2YO2S2Z!#8J-O!#8J-OQ2ZO2fV!#8J'2ZQ!#7c3V!#7c024O2Q2W!#7$12WQ!#6x/2WQ!#6SB!y2/\f[fY!y6$V!y22\!yh%!y2IR!y25VO2S2[!y2+\fTfW!y2~!y22YfXfQfR!y2<R!y2<!s@'lfXfVfS!y2/XfP!y2,OfNO3S2]!y25]!y22\fYQ2\fP!y2']O2S2^!y2/P!y2/PQ2^O2fW!y2,^!y25W!y27[!y23[!y22[!y2BQ!#<X,2;Q2<Q!#<>RSQ2>!#9C/@Q1UfOO2S2_O3O9fZQ!#<&~!#<&N^f]!{e$X!#Jt%TQ!#;}$Q!#;}/PfOO3S2`O2S2aO!#;}%Q!#;x1_O3S2b!v`%bOMQ2HQ2IfN!{y3WO2S2c!#;n&VfU!#L+$fW!#;=%RO2S2d!#Nm$fG!#;y&!#;q+Q!#;q5QO2fBQ!#;f+aO!#;f0O!sR,Q2Mf^O1O2Q!#;A/cQ!#:z%2R!#=2$f>OOf=Q2Sf<Q2UfYQ!#9g1!#3A%^f]f[f\fZfX!#3A1_f\f[!#3AJU!#3A4YO2S2e!#3A'ffWfZ!#3A~!#3A0\f[fTfU!#3A;U!#3A;!s@'lf[fYfV!#3A-[fS!#3A+RfQO3S2g!#3A4g!#3A1_f\Q2ffS!z5'gO2S2h!#3A-S!#3A-SQ2hO2fZ!#3A+h!#3A4Z!#3A6e!#3A2e!#3A1e!#3AB!xl+`f]f\!xlKV!xl5ZO2S2i!xl+jfXf[!xl~!xl2]f\fUfV!xl<V!xl<!s@'l!{z$W!xl/\fT!xl,SfRO3S2k!xl5k!xl2`f]Q2jfT!xl'kO2S2l!xl/T!xl/TQ2lO2f[!xl,l!xl5[!xl7i!xl3i!xl2i!xl@!#9,dW!#9,7SO2S2mO3O9f^!#9,~!#9,Obfaf`!#59$!#HD%!#9,$U!#9,/TfSO3S2nO2S2o!#9,:mO3S2p!v`%p!#9,'R!{w3[O2S2q!#9,&ZfYfQfPfOf[!#8Q%VO2S2rfN!#9D%!#95%!#9,+U!#9,5UO2S2sfF!#90,o!#901!wD$t!#93-b!#934q!#93,!#OG%OOfAQ2Sf@Q2Uf]Q!#Kt6bf_f^!#3%JX!#3%4\O2!v,,]!~{~!~{2`f_fXfY!~{<Y!~{<!s@'lf_f]fZ!~{/_fW!~{,VfUO3S2u!~{5u!~{2cf`!v53]O2S2v!v8'W!z3'uO2S2w!#3=-W!#3=-WQ2wO2f^!#3=+w!#3=4^!#3=6v!#3=2v!#3=1v!#3=@!w|~!w|/af`fYfZ!w|<Z!w|<!s@'lf`f^f[!w|/`fX!w|,WfVO3S2x!w|5x!w|2dfa!w|3^O2S2y!w|'X!w|'xO2S2!#at/X!w|/XQ2zO2f_!w|,z!w|5_!w|7y!w|3y!w|2y!w|>!#89d[!#897WO2S2{O3O9fb!#89~!#89Offefdfc!~U$^f]f\!#89%Y!#89/XfWO3S2|O2S2}!#89:{O3S2~!v`%~!#89'V!xz3_O2S30!xz'^f]fUfTfSf_!#7]%Z!#_F%PfO!#8>&!#86+Y!#865YO2S31fJ!#86,}!#861WO2S3!#JC/f!#86330!#86,!#Kd%OOfEQ2SfDQ2Ufa!#860!~6~!~6,cfbf[f\!~6<]!~6<!s@'lfcfaf^!~6/cf[!~6,ZfYO3S33!~6433!~62gfd!x:3aO2S34!x:'[!y-&33O2S35!~6/[!~6/[Q35O2fb!~6+35!~65b!~6634!~6234!~6134!~6?!va9^!va<!s@'lfdfbf_!va/df\!va,[fZO3S36!va56!va2hfe!va3bO2S37!va'\!va'6O2S38!va/\!va/\Q38O2fc!va,8!va5c!va77!va37!va27!va<!#5od_!#5o7[O2S39O3O9ff!#5o~!#5oOjfifhfgfd!}:$af`!#5o%]!#5o/\f[O!{T$:!#5l939O3S3;!v]$3;!#5l'Z!xu3cO2S3<!xu'bfa!#o\%c!#5;%^!#YD%!#ol'f!#4i+f]!#5l5]O2fN!#5i+!to%!#5i,[O!#5f/j!#5f4<!#5f,!#HE%OOfIQ2SfHQ2Ufe!#5f2!|j5`!|j<a!|j+gfefb!|j/gf_!|j,^f]O3S3=!|j5=!|j2kfh!vs3eO2S3>!vs'_!|j'=O2S3?!|j/_!|j/_Q3?O2ff!|j,?!|j5f!|j7>!|j3>!|j2>!|j=!vE9b!vE+hfffc!vE/hf`!vE,_f^O3S3@!vE5@!vE2lfi!vE3fO2S3A!vE'`!vE'@O2S3B!vE/`!vE/`Q3BO2fg!vE,B!vE5g!vE7A!vE3A!vE2A!vE:!#4/dc!#4/7_O2S3CO3O9fj!#4/~!#4/Onfmflfkfhfg!#C+$!#4/%a!#4//`f_!#4/$D!#4/:CO3S3E!v]$3E!#4/'^!xs3gO2S3F!xs'ffe!#ga%g!#3V%b!#TF%!#gq'!#{A&!tb&!#4/3aO2fR!#4/,D!#4/1_O!#4//n!#4/4F!#4/,!#D>%OOfMQ2SfLQ2Ufi!#4/2!|N5d!|N+kfiff!|N/kfc!|N,bfaO3S3G!|N5G!|N2ofl!vY3iO2S3H!vY'c!|N'GO2S3I!|N/c!|N/cQ3IO2fj!|N,I!|N5j!|N7H!|N3H!|N2H!|N;!v%%lfjfg!v%/lfd!v%,cfbO3S3J!v%5J!v%2pfm!v%3jO2S3K!v%'d!v%'JO2S3L!v%/d!v%/dQ3LO2fk!v%,L!v%5k!v%7K!v%3K!v%2K!v%8!#3Odg!#3O7cO2S3MO3O9fn!#3O~!#3OOrfqfpfoflfk!#@d$!#3O%e!#3O/dfc!#3O$N!#3O:MO3S3!#pz$3O!#3O'b!xq3kO2S3P!xq'jfi!#b'%k!~v&f!#O\%!#b;'!#rz&!tb&!#3O3eO2fV!#3O,N!#3O1cO!#3O/r!#3O4P!#3O,!#Ay%OOfQQ2SfPQ2Ufm!#3O2lfnflfi!|2/ofg!|2,ffeO3S3Q!|25Q!|22sfp!v?3mO2S3R!v?'g!|2'QO2S3S!|2/g!|2/gQ3SO2fn!|2,S!|25n!|27R!|23R!|22R!|29!uq+pfh!uq,gffO3S3T!uq5T!uq2tfq!uq3nO2S3U!uq'h!uq'TO2S3V!uq/h!uq/hQ3VO2fo!uq,V!uq5o!uq7U!uq3U!uq2U!uq6!~{ek!~{8gO2S3W!~{$r!~{~!~{Qvfuf!zd$fo!#?X$!~{&i!~{0hfg!~{%X!~{;WO3S3Y!v]$3Y!~{+f!xo3oO2S3Z!xo'nfm!#\m%o!~J&j!#Lk%!#\}'!#lp&!tb&!~{4iO2fZ!~{-X!~{2gO!~{0v!~{5Z!~{-!#@m%OOfUQ2SfTQ2Ufq!~{3!{z$rfj!{z,ifhO!#Y74!sB%jfiO3S3[!|'2wft!v:3qO2S3\!v:'k!|''[O2S3]!|'/k!|'/kQ3]O2fr!|',]!|'5r!|'7\!|'3\!|'2\!|'7!uX5kfjO3S3^!uX2xfu!uX3rO2S3_!uX'l!uX'^O2S3`!uX/l!uX/lQ3`O2fs!uX,`!uX5s!uX7_!uX3_!uX2_!uX4!~[eo!~[8kO2S3a!~[$v!~[~!~[Qzfyfxfw!~_$rfqfp!~[&m!~[0lfk!~[%b!~[;aO3S3!#<u$3c!~[+j!xm3sO2S3d!xm'rfq!#YY%s!~&&n!#K?%!#Yi'!#g:&!tb&!~[4mO2f^!~[-b!~[2kO!~[0z!~[5d!~[-!#?y%OOfYQ2SfXQ2Ufu!~[3!{a1mflO!#dU2{fx!uo3uO2S3!$1c&fo!v|0nfm!v|%f!{g/o!{g/oQ3fO2fv!{g,f!{g5v!{g7!$-q23!$-q13!$-q4!uB0|fy!uB3vO2S3g!uB'p!uB0ofn!uB%!$15/p!uB/pQ3hO2fw!uB,!$155w!uB7g!uB3g!uB2g!uB2!~%es!~%8oO2S3i!~%$z!~%~!~%Q~f}f|f{!~,$vfuft!~%&q!wg0pfo!wg%j!~%;iO3S3!|F%3k!~%+n!xt3wO2S3l!xt'vfu!#WS%w!}P&r!#Iq%!#Wc'!#cO&!tb&!~%4qO2fb!~%-j!~%2oO!~%0~!~%5l!~%-!#?#%OOf]Q2Sf\Q2Ufy!$',2!vY,{!uU3xO!$&['r!v_0qfpO3O2!{E/s!{E/s!sT0rfq!w5%mO2fz!{Y,m!{Y5z!{Y6!tZ%yO2S3n!{c3n!{c2n!{c3!tn+t!tn/t!tn0sfr!tn%oO2f{!tn,o!tn5{!tn<zO2S3p!tn3p!tn2p!tn0!}Qew!}Q8sO2S3q!}Q$~!}Q~!}QPp+01Cp+01Bp+01Ap+01@!}a$zfyfx!}]&u!w^0tfs!w^%rO!}]:qO3S3s!}]%s!}]+r!{-3{O2S3t!{1'zfy!#Ua%!{W&fv!#HS%!#Uq'!#`}&!tb&!}]4uO2ff!}]-rO!}]1s!}]0!uq$!}`5t!}`-!#>+%OOfaQ2Sf`Q2Uf}!#<c2!{-$v!{-/w!vN0vfu!vN%uO2f~!{-,u!{-5~!{-<}O2S3!$1e23!$1e13!$1e0!t_,x!t_0wfv!t_%wO2!x_$!tb,!$3?4!sG$!te<~O2S3x!te3x!te2x!te-!|ke{!|k8wO2S3yO3O9!xF$!|n~!|nTGp+01Fp+01Ep+01D!|x-~f}f|!|t&y!wk0xfw!wk%z!|t;yO3S3{!|t%{!|t+v!|t2!xO&S3|!|w'~f}!#S]$!sA$!|I&z!#Fr%!#Sp'!#^P&!th&!|z4yO2fj!|z-z!|z2w!|z4G!|z5|!|z-!#<}%OOfeQ2SfdQ2Up+01B!|}3!{7$z!vJ0yfxO3O2!{4%B!{4+!sI/zfyO3O2!{E8C!{E;!su&S3}!{H3}!{H2}!{H/!tL5{fz!tL<D!tL?CO2S3~!tL3~!tL2~!tL+!|ld!y&%!|o7{O2S40!|o'G!|o~!|oTKp+01Jp+01Ip+01Hp!|y0!#:},!|x&}!wc0|f{!|x$41!|x:40O3S4!v~%42!|x+z!|x6DO2S43!|x&!tK,!#R$$!sG$!|M&~!#Eo%!#R;'!#\S&!tn&!|~4}O2fn!|~,!t{%!|~-{!|~4K!|~443!|~-!#<F%OOfiQ2Sfh!|~&F!#:}5!vK-}f|!{0<G!{0?FO2S44!{024!$5814!$58+g01<F!{2eC!{28~O2S45O3O9S46p+01J!{5~!{5TNp+01!x1$Lp!{D'!{:$!#9?2!{5%p!{@$!wk-p!#9Q$!{;%7!{;;5O3S4!w3$Q48OMS49!#3C1!v8'49O6!{Y&}!{Y6GO2S4:!{Y-!to%!#Ds$!sG$!s[%p!#6K$!#Zs%!{b+!sx+!u=&!{_3!s=$O2fq!{b-7!{b2~!{b4N!{b5:!{b-!#;+%OO!#{u+O!$x\6!s5/!$xb$4Q26O1S4;O1O1S4<!$yU'4=O1S4>O1S4?!$xx/4@fk!|j&I!|j,!wN%!%6U~!%6UNp!z45!#6H+!z/,!#6f+!#6W,!z2,Af0O3OO!#hR$!sV+C!#hX'!sU$f1!#h[&!#]C/!sP$f2!#]F$q!x}&E!{<3Df3!#>#+LO2!#4L1!sZ$f4!#4O'g01=aS4A!{7$!#;_eI!#3S75O2S4B!#;_&P!#3P~!#3PRTp+01Sp+01Rp+01Qp!#3d9J!#3P+G!vo3Ff5!#3P$C!#3P:BO3S4D!#3P$DOM!#34&p!#;5+!#37/MO2S4E!#37%S4F!tY1!#QC1M!~d,HO2S4Gp!#G^+!#Q\'!#3I-G!#3I-S4H!sf,GO2S4Ifw!#3O,C!#3O15!#3O3T!}z%J!#3R0E!#3R%S4KQ2R!#4{&OOfrQ4@fq!~M&O!#<9,3i214DLENpB1121i223DLO!s3$2i234DRNG!s4$3i244DATA!s4$4i252HW!s2$5f~!#36~!#36R!#:?;!#BX+!#Bq+!#Bb-!#:B+Q1[!yY$!#3<0!s\$B!#3</A!sP-!#3B8B!sH-!#3H,D!{43C!sN-!#3N%K!#3N7D!sO/!#3T&Y7S4LQ1<g01YUS4Mg01UBS4Ng01[2S4OQ13Q14Q1PO1S4!s'$Qg01GaS4RQ4!$xK$7O1S4Sg01HDS4TQ4QQ4SO2O3S4UO2S4VO2Q1<Q1MQ1<f0!zf'SO2S4WO3i261bpB0126S4XQ!tZ$!|p-rQ4V!}=%Xg01M>S4YQ1<Q4W!{M,!}>&!s5'rO2S4ZO2S4[!sb&g01[ZS4\!st+6g01]>S4]g01]fS4^Q!uf$VLS4_!uK$;Q4UO3O3S4`g01^RS4aQ4N!uP$UO3O6S4b!uF%Q4`Q4WQ1<eO3S4cg01?4S4d!#7D3g01@SS4e!#7IC!#7/+;g03c9S4f!sZ/4hopsg03dZS4gg06FbS4hQ4S!w8%1O3S4i!#4t+!t=G\!%?e$Q1BO2S4j!sc'O2S4k!tS$6H@S4l!#9RE!#9K$!t[%!{[$O9Q4kQ1\Q!s},!sm'Q2;O2S4mf0!tM+Q4mf!u&Hg01mVS4n!vA%hk!v>4O2Q4ng01EP!uvE!wa$FdS4oQ1DQ2:f2g01NZS4pO4O7pB0000O9i271pi281fi291zn2001127000120128129i2:2x0i2;1l!sE&:!sE$112712;!%H6%4qO9!s{'p!#<I~!#<I~!#<I?!#3j-S4r!#Lx$2!s<+MO6S4s!#<9'!#;qC!#;d84HQ!#;=1!~T$tQ4ZQ!#:w$!#:dHQ4RQ1HQ1!%B''!#GV:EQ23O1S4u!#GA&v!%A511S4wQ4TQ1HQ4w!#5S$xg01`1S4yQ4^!t7$GQ1OQ!#6B$z!sR$!s7%vO1O2O3!sI'r!sA'v!sm%{Q4UO4S4!%K>$6O1S4}Q2Hg01JUS4~Q1<Q!s+@g01KB!%BM$50g01KoS51Q1<fsO2Q50O4Q!s5%zO2S5!s8/!wL$O2S53!su&50!s?%Q4Z!sa&S54!sT/LO2S55!tQ0!sZ,I!t=1~O2S56!sL32R!t$+7O!t&0DO2S58!u[6!sb'fx!sa+9!tB'GO2S5:!t34O!sP+;!t1/CO2S5!t'9Q2K!sZ+=!t>&|O2S5>!tT3u!sN+?O4!u9$2U!wg<!s\+y!s\+@!t^,MO2S5A!vg4J!sR&!u1/KO2S5B!t&9w!t&+C!si'WO2S5D!sO3v!sO+E!t+,Q4FO2!u1>Q4HO!yL3@O2S5F!sO4K!u/6BO2S5G!t$:t!yI1{O2S5H!u+3!sK'S5I!w7%O4S5J!#T4+!%LE04?O1S5K!}l+5!zr$M!#F_6Q4YQ1=Q1IO1S5N!t<$IQ4xO2S5OO2Q1MQ5Ng01MXS5PQ10Q4@O2Q5OO3dS5QQ4YQ2:Q4pO2S5RQ1MQ2:g01O:S5SQ4xO1Q4p!sP$T!t5'\g01P:S5U!#<y$5VO1S5WQ51Q5VQ4oQ!s?$Q4|Q4}O4O2S5X!tS&Wg01PfS5Y!s~%5X!s~$Zg01`]S5[Q!%h|%1S3S5\g01T;S5]Q2H!zT<!w#&IQ5H!wE&GQ!~G%A!wo4:!sH&FQ!}g3EO2S5^!sW1!{C&!#L/+IO2O2Q!}=%!~;'!|o+}O2S5_Q!zL%O4S5`!|ZC!xx'a!tU,NO2S5b!yq3!#L~-U!#Z:%!zY%S5cQ!#4r'!#3P&f0O2S5dQ5C!|#-!#Om4!t:$!$3=&O2S5f!tv:!sf0p+0!#9z%!#OI%!{\+3!sY;Q5e!#Nm%!|a-!t5A!#==0G!#JR0!t@+>Q!#4e$S5gO4O4fsQ5Mfr!|&&P!#Oc,2i2<1tpB012!#G'%f0O5Q!#Fy$4sQ!}8$!|f7!#<a94!#<p3!#<s61!%o8'!sA/4!#<C$5h!~4,i!#=/,5j!#=@0!s$5S5k!#=R%5kO2O3S5lg01I7S5mg01Ic!#=T+27O1S5n!#=T+!t'$!#=T6OQ!tS$!sA'3Q1QO1S5o!#_}0EQ!u+,O1S5pQ4TQ5oQ5p!tV%qO4S5rQ4}Q2H!vr%2:!~+%LQS5sQ1;Q4ZQ4ZO3S5t!#5H3!vL8EQ4<O1S5u!tF/!#@],S5wO2S5x!st6!#66-yO2S5zn010!s#$20000S5{!#6G:!#6?'5lO2S5|!#6?&Q!#6:$5MO2Q5|O3dS5}Q!#6/&Q5SQ5l!#6&+~!sp$!#5j3!v?$O4O2S60!#5j&Q5Y!sa%60O3dS61g01QWS62!|&$\Q!#5X-!#3^4!~b3D!~X+fQ!|$'f0!|#;=1y!|#$=!ws%Q!wn,NO3g01UgS63Q1;Q5MQ4_Q5o!s2$qO3O3S64Q!sB+!#FY%}O2S65O3S66!w5-101Q5{g01W7S67Q5tQ5LQ5wQ5yQ4}!yY$qQ4Y!v=$wO2S68!s4'yO2S69O9O4Q5tQ2:!#:H$f0O2S6:!w>'tf0O3S6;Q2:Q6;Q!#bN6!#R'PQ!#QNQ4k!s[$!#Q-VNO9Q!#M~2T!#M~~!#M~RXp+01Wp+01Vp+01!yY$!#N0+P!|L$!u?$!#M~+K!#7g2J!#M~/6<O2S6=!#XK$6>!#N+/6?!#>&ECQ56!#8Q%^Q54O4S6!#E_,PO2S6A!#9U=p!#EY%6BO2S6C!#<t$6DQ5<!#>U3HO2S6E!tR70Q5>!s`&F!t'3LO2S6GO2S6HQ!#I'0!s;$I!sj'=Q53Q5@O!u8$J!#HKD_!t?&K!sw,QO2S6L!u]8!#>o%XO1O2S6M!#FM5OO2S6N!t54!#A~$S6OQ5DQ5a!#?'?!tN$!$ee&S6Q!#HL@!#?'-K!#gN/6!#Ma&!#B8,!#?-36!$e@&S6S!uE6FO2S6T!tH?6<!#>|,FQ59!#C2%6UO4S6Vfv!#5Z$f1Q5xQ!#8~36Wfu!#6B%S!#h$0>1KpB112>f1!#4B'g01XWS6XO3Q4bQ4c!#?T%6?Q!t7$5x!ss5!#U7B!s;'!#U/'6Y!#;P+!s9'Z!#>[%6ZO2O3S6[Q!#U&126O1S6\!#>9+!sl$2O3Q!#Tl&6]!#=Z%!x956@Q!|j+6D!y7$!|A%6EQ!{%'!vl%^!$4x+!#LC0!#=U/6_O2S6`!vw7!#<w/6[O2S6a!#<w2xO2Q6aO3d!#<t/6[!#<t&!#<q8!uV$!#<q$b!#<q-!s^$6b!su$!#KP%!#<l2!s+;59!yg$0O4Q6T!#4B%cQ!}P+!zL+6!|k'dQ5d!#3u3IO2S6e!w71K!#3d2MO2S6fO2S6g!#3d$!#4O'5=Q5G!}h&S6h!#3WD!#6D$S6i!tQ,RO2S6j!sJ-!#3W3Y!#KH/!x}-FQ5DQ6O!#36?!t,$k!#K;'!tf:!#333L!#K87^!sY;Q6k!#K83!#6u'!sZ9!#:O0K!#:O+S6lO2S6mO2S6n!#L[,!#7^$O4S6oO4fwQ6`fv!{'&T!#B@-!#K<96?Q!|1$!{b7!~f4!#Jj-!#Jm3!s%E~!|{'p!#352!}@/q!s95r!#3R&r!#3R$sg05KdS6t!#J_5!sf$!#J_,EQ1e!sl%u!sE$pO1S6vQ4TQ6uQ6!#ae$6wO2S6x!#3t%!#39:!#J41EQ!#J++S6y!u$1zO2S6{!#3U6S6|!#3X0sO2S6}!#3X16`O2Q6}!#3X3s!#3XAx!#3X'~!#3X/sO1Q6~O3dQ!#IC7!~H0!#36,6d!#6Y-eQ!~''!z&%f0!z%>=!#Ha%6`Q4_Q6u!s2$wO3O3Q6{g05MnS70Q6_Q6z!wP$w!#H9%!vY$71O5O4g01b9S72!zf'|g01cQS73Q!#xj$XQ1KQ!&Bu$Q1q!#?N+!}[,S74g01d8S75Q11!|i$JQ2MQ1qg01d]S76!sn%!sa,!tS%!#@A,!t2'!s{'!sH&!t1-7O<fsO4Q!t:$e?S78!#4M%Q1qQ1r!#4]-g01edS79!#3R%R!u/%1rp!$-E&!sW$1RO2S7:!s4'Np+01N!s<$O2!&Ha$!s+%g01fUS7;Q1|Q20O2S7<!$PT$Q1|O2S7=!tO'0O!#zx$rQ21!si'S7>!s/'?!t8'!s\$@g01g=S7Ag01gYS7B!t,%f1O3!#J;$i2?2Ha!xS$?S7CQ7@Q7A!t9'1!tq-!sF$Df1Q4Yg01h=g01hc!t7'O2Q7=eS7EO1S7FQ7>!vt$BQ1[g01iDS7GO1Q1CQ7GO1g01j0S7HQ1Bg01jNS7IQ1Bf2O2S7Jf!sE$lS7K!#6$$4S7Lg01kJS7M!s8$g01khS7Ng01lLS7O!s;'m7S7PQ4n!#uN$n6S7Qg01nVS7R!t7%oAS7S!s1&dS7T!tm$5O2S7UQ!s4&4!xt+VO3S7Wg020GS7Xg020nS7!yA$!s<$1QS7Z!sY$rO2S7[O3O4g0224S7\O7g022TQ!ti&Q7QO2S7]g0236f0f2!#dE%6!#cB%2:g023hf0f2O2Q6XO3dg024!t_%rf1O3O4S7^i2@4__ffpB212@i2A8__varmap!s8$Ai2B5__wit!s5$Bi2C4__x1!xF$Ci2D4__x!~%%!&Nx'!$BM$af0f!ui$_Q2CQ7_!uI$O3!x_$C!s+$Df0!#:h2Q!#N9-p!#<p$i2E7__arith!tR$Ei2F6__sat9!s6$Fi2G!s6%8!s6$G!s<'H7!s<$10!s7$Hi2I4cstr!s4$Ii2J3HK!sA%J!u&&6=Q6>O3g0253S7`!u=%!};%6mO2S7a!~T$!#TY~!#TYlP!#TY5V!#TY~!#TYRZp+01Yp!#Tc/!#{m6Pf0!#S{+!#FZE@Q53!#DX$7bQ6I!#j}$!#DS'!#B-'6g!sK&c!#:[,!#E/'JO2S7d!#;80i!#FZ2NO2S7eO2S7f!#FZ%!#G4&5=Q5<!#E4%S7g!#FZD!#H\$S7h!tQ,SO2S7i!sJ-!#FZ3Z!#3Z$j!#De,!#=%'KQ5DQ6F!tO%k!#F`;!t3$!$nz&S7!{L$n!tr:!#Ff3!&B%/S7o!#EF&!#R5'!#Fi47!$nX&S7p!#m-+7qQ!#W^1!#Fo@L!#k%9!#Jm&O4O4fxQ6{fw!#?`%U!$Pv-pB0129g06IXS7r!zE6!#\&+!zO8p!#\4'p!$'H'Q6l!tc'!}:,!$FT+!$Mb1!$&e+@f~f}Q6Gf|Q6n!$&c&fwfvp+01\p+01[p+01Zfuf:fqfpQ!#@f'Y!#@f6Y!#@f0sQ!#@a3Q!#@\$Y!sW-!#@\-Y!#@\777O<ftO4Q7sQ!#@G$Z!#@G1!&G#$!#@B$M!#@B1MO2Q!#@71O!#@75Q7<Q7?Q7CQ7DQ!#>'%[Q!#=x-Q!#=T%Q!#=J'274S7t!#;Z+!#=@%Q7QQ7N!s=9RQ1BQ7[g027XS7uQ!#<_$4!{p$vO4Q7\O7!scBvg02;7S7w!sc&1vO2S7x!sc&O7Q7]Q7^!#<A$!#<5$!#<+$!$Wi&r!t=$Q1tQ4S!$,c$2f!#:%$E!#:[$!#:g-S7y!#:_$!#:W$!#:P$S7zQ7zO^Q2CQ7aQ1rO2f0O6i2K1!sN%KO4OBOBi2L3sf!s|%L!{^$>!#[:'Q4pO3g02<AS7{!#hV~!#hVtM!#:{5S!#:{~!#:{R!#3M6!#3C7!#hV+J!#5<2I!#hV/7|O!$7V4!#;UEE!#e`&Q58!#;R%N!#6i=p!#;C&}!#6T-7!#W;66OQ6C!#;?%!#8@'=!#c1-!#;<86F!#Y}+!#:v7W!#4k$~!#dd,!$#L'aQ5D!#Wt%!#:s;PO2S8!%ul&S81!#ZXLJ!#:p/8!#9P+!s\<Q8!%uA&S83!u#-^!t;?7|!#:S,6!#uW%O4O4fuQ5zft!#:S%R!#f6-Q7`!#IU$Q2:Q2:p-0f0Q7Ag02<`S84n01126!#f|&i2M1e!~M$Mg02==S85Q4pf0O6Q84Q7{Q84f0O2S86!#33%!#I9$>!sl&1!#u[$f0O1!sF$>i2N2b!#4P$NOBOB!#3V$Q!$X:lH!$X:6!{P+2S87!$X@&O!~E~!~ET!#>X6!$Bp2!~%%!~E+F!$\13!~E088O!$XF887O3S89!yO$89!$XF0C!{k6LO2S8!$dW-!t\,!#?d,!sP$Q4I!$CK0!%4%&!u%,!$dV6FO2fv!$Cn+!u0%!#C5-!x+'O!$X30SO!$d\28!$d\-!$f$%OOfqQ4@fp!{s&N!{s/!{B%!#Q<$!zy%3!s+$4!s+$5!tL$!vV&1!$d$~!$d$V!yE<!$Wf+!#8n+!#Dk,!yH0WQ1Bf2f0O3!$Wt0!s`$G!$Wt/!s_&f3f1!sT$!$Wx8G!sL&4!$dD$!$W|-I!zp3H!sR&5f!sP$!yw'PO!$X$6I!sS&6f4!sS%!$r'$!#3AlM!#3A8!tC$7f5O3S8;O2S8<!#3H&!$$?~!$$?~!$$?=8;!#3C$=!#3C:<O3S8>!#3C$>!#3C0HQ6!t:2!#Ks1QQ6!s8$!$z}2p!%,&,6RQ6Bf{!~l-=!~l28!%}N$6MQ2OQ6SQ2R!#3r&OOfvQ4@!#zM8!$cG$!$c@$!$c8$!$c0$!$c&%0!~8~!~8T!ve2!#8R+!#On+!#P@+!w'-!x8,D!zv&1!#8b,!~>0!sf$F!~>0!~l+!sZ0!~D9!~j+!sR0!~J-H!$?t5!~v%!sX0!~P&O!~P8!~}+!sY1!$c\%2=YS8?p!{M'!#5K$f6!sR'f3O6Q1MQ1=!z{$?O1S8@O1S8Ag02?7S8B!v$&RQ8!#Q^'!#D:$8@!tG$!&rJ$>f6!#GQ%!si$C!u'$3g02@<S8!#c1$xf7!tD'g02@[S8E!s>%!tf$!#3H&!u;,f3O5O5!s^$O1!$%]/!#ML`!$a|4Q4gQ4hf9!$aq'!#Mn~elf:!#aj~!#aj~!#aj;!#6++MQ1!#MP6S8F!#5V%JQ7m!sd1!#ZU1SQ7ep+!%;Z3!#5`4Q7oQ6ff}!#5\+1|O2S8!&Rz'!#Z7'8HQ7jQ2OQ7pQ2R!#BW&OOfxQ4@!#]K4Q4x!$Pl$!#OV>!#ct$!#K618!$UX&S8I!#d5-7cQ5^!#O>&7dQ!#c&07kQ!#a<'!#`&=8GO2S8J!t-&K!#_f0S8LfxQ5M!#_i6Q5QQ5TQ5Z!$-8Ta!t4$0!$+w$!uJ$!#dR'!tl+7f!#bf'!#fV&!$Yv0!#e=&!#FJ+OO2S8MO!$RN%!#fx'5=Q58!#du%O4S8N!#fFB!#hH%8O!#fF+TO2S8P!vZ3!#G7-[!y&%Q!#d?+8R!wq,6iQ5dQ6K!#RQ?!t3$S!#RQ'!s5$U!tr:!#RT3N!#RT0V!#fF'I!s\;Q8S!#RT'W!#hM,!#iv&8K!#iv,8XO4O4fyQ5Mfx!x{&V!$,KE8FQ!yZ<Q5lQ!$N;'!sL$!$IF-8H!$N6$8Y!$:y78Z!zS9}Q5~Q61!$%38!xj5!wk3D!wk'8UQ!uj'f0!ui>=!u'4NO3Q64Q!$Jl38ZQ67Q8Y!$Jg568Q!$JQ%8!#xN$!$JG&8Yf0O3S8[!s3$[!#`og!#:I;=!#:I~!#:I->!#:I%T!#:I5Z!#:I~!#:IR^p+01]p!#l4/!#mx7!#:I+Q!#:I:\!#5oD6KQ5^!#\@%BQ8IO4S8]!#43+VO2S8!#]&>p!$F]%8_O2S8`!#4u%aQ6e!#6B'b!#3V9<!sS&b!sv3R!#3#$c!$J5%!#a&'=Q6IQ7h!~{%d!#usD8!t/&e!uF,WO2S8f!u@8!#6S%^O!$=O/!s`+UO2S8g!t24!#9K$S8hQ5DQ8!$=m@!tK$i!$=mSQ!$=m6!#9a+!#6b4i!$b#4!$XH&8KQ6TQ6i!#:7&jO4S8kf|Q6Wf{!#3w%Y!#M^3!$I$+8YQ6XO3Q!#lgi!~v<<!~v~!~v0=!~v&S!~v6Y!~v~!~vT!~q2Zp!#yk:!~v,P!~v9!~sFF!|K'Q7d!#Ad$!{a6!}k1PO2S8l!#>A'E!~]+!$Vc08hQ8`!~7&!$_u'=!zS/!~498bQ8!$FH9!}n%]!}n1!#Ap'8OQ5D!#3<%!}P<VO2S8m!}PTP!#A70!$Fw'!$'V+!}S5m!}S5!#E;&8KQ5^!#>K%O4O4f{Q5xfz!}M&X!#lD54p!#lD-84Q7A!#l?2O2e0pB012OQ85Q6X!#l;&!#l1&S8o!#l4&!~B,4pO3!%6v%4MQ8lQ4OQ4QQ!%8-+5O1Q!%7~$!ux,3S8pO2S8qO!%8''=!%$3$8rQ1=Q8@Q8rQ!#T7'Yf0!#T601<g02W^S8sQ1>Q1;g02XIS8t!s1%Y2S8uQ1>g02YPS8vf0O1O4O3S8wO2S8xQ2Ui2P2bsn1011!us$21112P00!t'+ZPS8!%|;$>f=O2O1S8zO2S8{O!#g,$6S8|!%9e1!xU%8q!ww$!sD%8AQ!#V44<O2S8}Q8CO3S8~O2Q8AQ1MQ!up-f0Q!tt$!tn5S90Q8{O3i2Q1o!tW$Q!tT&8yQ8}O1S9!y[%!sv$5dQ!u#,Q4Y!s:$!sF$91O2S9!tw$!va&Q!v\$Q!vW$Q8vQ8~!vS%g02[bS93!t+$O6!w[,XQ8n!w\,f5!&zr3Q!~B$!v-&4\!v=-6!$Gy%8lQ!%;y'8pO3S94O3S95g02]BS96!sG$Q!sA$!#ZQ$8rg02^bS97!tS+95!$+y'8@Q8w!uc$PS98O5S99Q92O3e!v,&!s5$Q8reO3!#Iv&\Q8kf|Q5z!#:q4!$tY<!$MY'!$pp4!$Pj&4PO1O1S9:O!$Oj29;!s95<!$O}%9<!|&$9=g02`BS9>g02`nS9?Q4p!$P0%!$\V-!sq$!sW$@!$PN&U!sD-:!sD%Q8pO5S9A!#U2;8]!#6-+8aQ8{!#Bm,!#Ar&8jO4f|!xO'!$P[34>O1S9BO1S9C!uO+2S9D!#>h6S9E!$PG/9=O2S9FO!$\y1zO2Q9FO3dS9G!$PJ/9=!$PJ&S9H!$PM8!ud$O4O2S9IO!$PM,!sa$9I!sa$Jg02aZS9KQ10!tk'!tx%!z[&_Q94O3!yt+98Q8zQ!#Nt$1\g02c=S9LQ1AO2S9MQ4oQ!s4$g02cfS9Ng02dOS9O!wT$<Q9@f0!wB6!s+/6iQ6T!#H-%5!#H-$9PQ8f!#9S28c!#Dw$9QQ7!$^1'!$&P1!#FG&!#<c+SO2O2S9R!#<?%!$$|'=Q6E!#Ed%S9S!#GPD!#Ix$S9T!#Fn+XO2S9U!sJ-!#<`3_!#<`1!z,+bQ5DQ8!#Hv$9V!#<c;!t0$W!%&9+9X!tl:!#<f3R!#G85S9Y!#<8+!#<f49W!#<f0S9Z!#@'-8K!#Jz&S9[!u/%\O4O5f}!$wb&zQ65O3S9]f|Q2UO5p+01ZO4!#<&%0!#UM%9EO2S9^f0g02e?S9_Q9^O1O;!#<;+4N!#<;0|!#<6&|!~T%`O2S9aO!%M6/8G!#:?'9b!%L~59a!uN$9bQ!%Ly$8G!#pS+aQ4[!sG'!%L^$!s3$6Q4]Q4^!t]$!#7T&9`O3S9cO3S9dQ!%LM'9`O3O6S9e!t]%Q9dQ8G!%LM%9f!#i@~hf>!#I}~!#I}-?!#I}%U!#I}5[!#I}~!#I}R_p!#Uz4!$Dt7!#I}+R!#Uu99g!|~6!#4K-9Q!|T&!#Ak'>!wS$2!#4N,9SO4S9hQ2UQ9\O4f}Q9D!|0$!|-$!#<eA!#<S1!s+$!'k]$!#<1$i!#<D4j!#<D&j!|=%k!$qo21eO1S9l!#;y,!%1&-!$ed01:O1S9m!sD$9`O4S9n!#<?/!uN%!s2&VQ!#4O19YQ8JQ!#3N&!#3=$O4S9o!%mW+!%07,!#<2+S9pO2S9q!vE5!$r,19kO2S9r!#<219DO2Q9rO3dS9s!#<20k!#<2+t!#<29n!#<2'u!#<2/kO1Q9u!sa$v!#j|S7hQ6I!#;'%A!#P>$9!%0L10Q9R!sH&!yi1?!yi2!#P=0!#:0&!#;9+T!#7i$;!#;e-5=Q6e!#9h%O4S9w!#;6A!#=$%S9x!#;6+YO2S9y!sJ,!#;64`!#;61!|5'8eQ5DQ8b!tJ%z!#;6;!t0${!#;6,|!tl9!#;64S!#;67}Q5!#[K<9{!#;62~!#>`-8K!#>`&S:0!#P|%~Q9qf}!zR&[!#k/59dQ8G!#k/,9gQ!{S$!{17Q!%=jG!s88!#HR1!s+/T!~i-:!~v/:2O1!s$AS:3!#3A%:3O2O3S:4Q5mg06K>!#3C+4;O1S:5!#3$+!s~$!#3C+!#3^-!tN$!sA&!%=Z/!s%$!'q5%!tG$6O1S:7Q!%=]$:7!tL%8O4S:9!#3u%!ve$!%=]%6L0S::!#lK&GQ8GO3O1S:;!#3[5!s/%6yO1S:<!ub/=O2S:>!sX4!#48$BO1S:!%we'S:@O2S:A!#oS1:B!#4NC:4O2S:C!#4N2qO2Q:CO3dS:D!#4N/:4!#4N':E!#4N8!v0$O!s~$F!#4N-!sa$:F!sa$G!#pw8!~T/9zQ!|l29}Q8JQ!{k'!{Z,f0!{Y>!#pw&:;!#D4%9q!%=4+:8O3O3S:H!sB,65O3S:I!#q;1:BQ67Q:;Q9pQ:=Q:@!#q;%:!%<n&!wt%J!s4'!wU$KO9O4Q:;!#qQ/:;f0O3S:L!s3$L!#eY~hfB!#BZ~!#BZ-C!#BZ%Y!#BZ5_!#BZ~!#BZRcp+01bp+0!#7<$`p!#em9Y!#BZ+V!$'Q$:M!$ph$:N!#B`/:O!#<JD8bQ7d!#7i$:PQ6!#<M%!#:U'[O2S:Q!#99=p!#ce%:RO2S:S!sp&T!#<u2!+7R$:U!#<x%S:V!$%Y4!t,+6E!sm&W!t83WO2S:XO2S:Y!#=:%!%/L'=Q55Q9TO4O4S:Z!#QJC6e!t2&[!uc,\O2S:\!u]8!#=:%cO1O2S:]O!#qw4ZO2S:!#ty3!#@F%S:_Q5DQ9x!tm%`!#=[;!tQ$a!$%g&:bO2S:c!u89!#=^4V!#=^-S:d!#=2&:eQ8J!s_;Q:a!$%j&:f!sX+gO!$k<,8KQ5BQ8eO4S:!#S}$:iO4S:jp+01BQ!%<]&:>Q!#854kp!&>1$Up+01^!#h2-i2R2K!${p$R!#r_':;!#r_~!#r_+A!#4+~!#4+-B!#4+%X!#4+5^!#4+~!#4+R!#4#1_p!#4#5!u?$!#4++U!#r_Z8h!}6'Q6N!#3x$:!#~DBU!#EB'!#3b2A!#IY1!$uj0:_Q:S!#33%!%H2'=!{7'O!#rp;:WQ!#5O'!~j8b!#H~0!#IS'9x!~I$TO!#rp>[O2S:l!#rpSU!#Hx5!~:@l!%<14!#]&,7d!#Jv%O4O4p!}_$:>p!&KC$!}g$!'hF-3Q!#r%'R!}d,!#r%0!#\l2r!#\l&!%9r$:mO2S:n!#\l04Z!#\l':o!#\l5:n!u5$:o!#\l%4Z!#\l1!sG&!#\l$!s3$!#\l6:m!#B-$p!#\i+!s9$!$He$<Q:pQ4Z!#\f$!#KF%:OQ!#59&:Ap!#4u6!#VvA!+B>%!#JD/q!#JD&q!v0%r!#V_/!%`v'5n!#VR7!ve$Q:mO4S:s!$AoA!#=e$54O4Q:QQ!#<_&:ZO4S:tQ2UQ!#7k$u!uX%!#IA2EQ!#I9+O2S:v!uw8!#I$2rO2S:w!#I$1:AO2Q:w!%<}2:rO!%<}?!uW$!#Hz$x!#Hz/rO1Q:x!%IWV8eQ5B!#;$%yQ!%Sy/!#A:&zO4Q!#>B'!sE+:Y!sE&{!#4'2C!#4',S:|!#~Y-!wM&[!#4x2X!#<[$}!$Bs%!%%B'=Q5A!#>a'~!#@PC!#C=&;0!#?k+]O2S;1!uM-!#4d3d!#4d/S;2!#5<+:WQ5DQ:_!s?%3!#4j;!t3$4!#Vg+;5!to9!#4m4W!#Vg6;6!#4p>;4!#Vg1;7!#82-8K!#C}&S;8!#4v+CQ!zo%B!zo&_!#Vm5!~O$!#Vm,:OQ!{s'!{T:!#bEK4!#Vp6f!~_$;!+Ef3S;!#x?4;;!#3,%;;O2O3S;<!%UW3PO1S;=!#V-+;:!#bf0!#w|,!tB$!sm$>!#bf$;?!#3B/!~m%!s2&`Q!#EGF:MO2S;@!#9y,!#Da&:!#^e&;A!#3`8!v5-4=!un3BO2S;C!#3rF;<O2S;D!#3r2vO2Q;D!#3r2;<!#3r@!v/$O4O2S;E!#3r-!s^$;E!#3rP!#3a$5!uz$FQ:\Q!~u':~O4S;G!w3,;3Q!|K2:zQ8JQ!{J'!{91!v6%!{9?!#;<$:RQ9cO3S;HQ;@g03E2S;I!t=$H!~+2Q:RO2!%E#&;@Q4aQ:R!#qK&!$&]%!#Pq$O6!|6/!xI'!wp:!|64!%RYW:6!{}3!y?/J!s95K!|B'K!{S%LQ!%RB7!sa$!|7&6uQ!#^x$!s/$!s]%!{@$N!|/&!u`'6{!zR:S;O!zU1LO2S;P!zU2;CO2Q;P!zU4L!zUBN!zU+Q!zU0LO1Q;Q!%QH;!yzA!~/8!#7G'|O2S;R!#E4/!zM1S;S!zP&f0!zOA!%Q|&;C!%Q|+;M!%Q|%Q70Q;B!%Qw%;MQ!%Ql$Q!%Qg$:OQ;O!#D:-fB!#Dc$!#OuyC!#Ou~!#Ou-D!#Ou%Z!#Ou5`!#Ou~!#OuRdp!#]$4!$Ob6ZQ2CQ;R!#\n$;T!#On+!#5x8!#5g$!#5B%{!%dm,!#5u%Q2UQ!yv+!}+&!yw7!%@;$6!%>5+c!%>56c!%>5/;U!%>5;c!sW-!%>5-cO!%>5;~O4S;VQ;U!%>8%d!%>81d!tB%W!%>;%W!%W?$;X!%>>+W!%>>4Y!%>>5S;Y!%>A6BQ!%>D3IQ1Bf!tD$Z!%>I&!%=HAS!s+$U!%=F&!~Z$[O3S;\Q7XQ!%T0$;\Q!%Sx$!%>A%!%=Z8!wV$C!sl$!%RG'!sw&]!y9$]!%RH/!#3A$]!%0W%!%=u5!s+$!%=r/!t#+p!#:4$!$qT0!${a&B!$r/2Q:N!$Ef$!sb+W!sb3V!sb&!&W=-3S;^!se$!%R9c!#3{;D!#3{~!#3{-E!#3{%[!#3{5a!#3{~!#3{Rep!#4$4!$,h6[!%RZP9TQ55!#\]%j!#Rp$!#M;'!#;S':}!#\K-!#9k$!&d}$!#4P&!$-N0;!#]83!'WA$5;!#Oj-5=Q5b!#Mj%!$;-D!#QR%;_!#O8+^O2S;`!sJ-!#O83e!#\v0!#6]+[Q5DQ:WO!#\v>!t,$a!#\vSX!#Dc%!#\qE;a!#\q3!#RQ'8K!#RQ+!#Ff&D!#8D%C!#8D%`!#8D39Q!%QT$!#:A6!#cB+!#:K7p!$4=0Q;^!$}7'!#s,&!$vv2Q8Gp!%:];:!sn$H!sJ&!'3%6!$vM+gp+01fp!{M'AfAf|f{f;!#:b+d!#:b6d!#:b0b!#:b;d!sW-!#:b-d!#:b;p+01@O4Q;b!#:b%e!#:b1!yq$!#:_%X!%Qt1X!#:\4Z!%Qt7!%Ne5O^Q;Tf0O!$U:%Q:Ug06LNS;cfBQ!#<C2;WQ;XQ!#;KJ!#;A+g02C?S;d!#;F8!%R{WQ7uQ7U!#;P%S;e!sVBUQ7wQ!%R^,S;fQ2TQ4nO1Q;fO8!#<:@S;g!uW$w!%R}'!#=r$hQ1tf1!%R~%!%mE,CS;if0fIfAO2!#<DLO2O6!%Rr$!%F=&!#f`$!%Fq9R!s+$!%Fk,!s\0!%GO;!s\3i2S2E!sr%Si2T3RD!sO%T!%;GmL!%;G=!%0f'O3S;jO2S;k!%;M&!%S6~!%S6~!%S6=;jO3O2S;lO!%;M8;kO3S;m!#U\$m!%;M0GQ81!t:1!#571PQ6!t5$!%;H8f{Q82Q7}fz!%+l+!tV%!#8n$!t\$;j!tI$7~Q2OQ83Q2R!%`|&OOfuQ4@!%Oa8!%FlN!%;T~!%;TP!x7,!%3b$!v{+!#9X+!%1%+!#9b-!%9?6!s-$1!%Fn%!%;X/!%9<$!%;X/!%EI'!s-&2!%Fx%!%;\:!%8:,!s-$3!%G&&!%;`-L!z,3!,=\&8!s-&4!%G4%!%;d'!%`q%!s]2L!sU&9!uS'!%G>%!%G@'!%;c$!{r$!{Y%f:!uF'f5O3S;n!%;j&8A!$ag+VQ8V!%;U?:O2Q!%;M+6Mj!s_&!}0$O!v^0N!t>&;!v6'f6!v^'S;oQ1!$]A$>f7O2S;pg03Ni!vC&O!#Ae$1S;qf4Q4YQ1@g06OBQ1?Q;og02LTQ1|O1!ud$!#>M'\!#>M6\!#>M0r!#>M;\!sW-!#>M-\!#R1<wO4Q;r!#<i%]!#>J1]!#>J,P!#>J1P!#>J4R!%i@g!#=#F;[!#QQAQ7@!%gm<!s+$!#Pv0!#y]$;qO2O;!yf3WQ;q!yf:;p!y_+Q!%B%'<!{t'f7O3S;sQ!%B'-O!sC&<Q;sO3f4!%A~&<O1!sh,9f8!s[+f=!|4'f8O3S;t!su0P!sC&=Q;tO3f5O5!sw'9O1Q4L!sP$!+=10>!s-&:f9O3S;uO3S;vO2S;w!y{,!sT$MQ1Bf0!se+f:O2S;x!#fa&5!#eW$yO2S;z!#}d%9!t@3;uO2S;{!t#6!#V'%!{<,|Q!sm<f9O2S;}!sl9Q;|!sm/~!sm/!|e+_!|e7_!|e0<0!|e<_!sW-!|e/_!|e=zO4Q<0!|e&`!|e2`!|e-S!|e2S!|e5U!|eJ!#G?>!#[ZG!s+/!#[f'!v?,1O3Q<1O3S<2!s-$Q7X!sT3!x}$<3O3S<4!#\'SQ;~!xQ/af0!sv&5!#\0+!y#&@O2!#\5O;{g02A?S<6!{`+O6Q;wQ!s7%>Q;u!$+E$!#:?0QQ;!'_W$<7!sP%!s;-!$+r$BQ<7!u1$}!tz$O3!z2,`!z27`!z218!z2<`!sW-!z2/`!z2={O4Q<8!z2&a!z22a!z2%8g02B_S<9Q1Bf<O2S<:!sO-Q<:!zY-!z6%S<;!z\,U!z\5W!#cE6<<!z_T!#Ns9;e!#MU+e!#MUB!t1$sQ;h!#M9-f0!uP$!uh$BO2O1f5!#MCBi2U5cstr!#98$U!ya0!ur%;xO2S<=eQ<=!#6d8<f;O3S<>O2S<?!#6WA<O!#w7$S<@!#5X:;O2S<A!#5X6;|Q!s]-!z<+a!z<7a!z<1B!z<<a!sW-!z</a!z<=|O4Q<B!z<&b!z<2!+z]$<;Q!y/V!#4h?<2Q7XQ;\!#3sQ;~Q;]!#3\3B!#3\Q<?!#3F%!x[$!#3E0f@Q<>!#3B$C!sL&!s8&!#3?'CQ1aQ<A!$pu%!%Y<~!%Y<&B!$jL%!$SE~uelfCf?p!$SD~!$SD~!$SDD!#8r0!#nC,!#B=$f=O3O3S<D!xl%!,T_'f=O2O2f=OMO6S<!%Yi&SQ:b!t;1!%ii1\!#bO%!&5|2p+!'dm4Q:dQ:!sf$G!#T%+<EO2S<G!#T+/<DO2O2S<HQ:]Q2OQ:fQ2!s^$!#cP2O!tE$BQ4@p!$'|8!%Z+E!$?;$!#gR1<H!#i5,!$9D'TQ5b!%Z%'!$?_$!$3m>:eQ6NQ!$Q/0!t63G!#h~&!$I4,O4S<!vP$BQ5Mp!$3?9!%Z7U!$>_2!#j4-!~y-C!s-&?f>!yA%J!wT%K!#l@6{Q6N!#{w1S<L!#ml2!$=&2d!#n>%!$+62;6Q6AQ!$;V0!t~Cp!{]$<JO!&>`0!$Y0'<M!#l6&C!vm&!$3v?!%X%1<FQ!wRB!%X//!sR'!%V,-<!%X2%<N!%X27<O!xQ<!%X5?!w+/!$/x$!u`-!$/-D!tp3!%Ww:<OQ67Q<N!%Ww?<N!$eL/!s|&K!un$f0O3!t<$!sA-!z35!%p&&Af@!#Z8&!sd,!$Y-~fF!#<G$!#9l~fuelfGfCp+01]!#9l5c!#9l~!#9lR!#rs1dp!#tw:!#9l+Z!}F3Y!x<&!%tt&BfA!#3Q$P!#9l$Q!#9l'AO2O2fA!$Y[H:_Q5b!#x,%P!~w?<P!#4a$R!#4a+!#z]'_O2S<S!#3c=!uH$!#3P+6j!#56'!'9@:!#}`$S<!$|i3!+x}$!#|n$!%Mb'=Q6AQ:!%%3%!#|nBA!t%&U!u7,`O2S<V!uu9!#FN$gO!#|n/!#}C';_Q5DQ;!v/-!#|n5!t,$W!#|nSZ!#I1+!vZ,!&R4:1aQ<W!#|s3!%RP?Q<Q!wZ-N!$#+%!#5G&FQ6Wp+01E!#5H%b!#k\-!&{J2!#419!%}i&@f?!#41/S<X!$f@$!&fh%!%,5%!s1$Q4[O3S<YdS<ZQ<Y!#M-%4[!#IB%2:g02NQS<[!$Et%!tD5!%}M&CfB!tD%S<\!z{%]f0O2S<^!tK$!#MW$f1Q1rf0!#Hs$2:Q!s~+!{P$1rO2S<_!$h=%`!{o$]!tX+Q<[f0!sJ&`!sz/0Q<\g02NnS<a!s1%PSS<bQ<\!#Nn+h!#Nn6h!#Nn0c!#Nn;h!sW-!#Nn-h!#Nn;p+01DO4Q<c!#Nq%i!#Nq1i!#U`,\!#];1\!#U]4^!#];7;Q1|Q9mO2S<dQ!&j='9mO!&j=&!,ya$!sH%e!sd'S<f!s/'g!&ic%!&j3$9m!&j3+!vz$?S<h!&j,/!sk,!&j,%<i!#Q#4f4Q7EO1S<jQ<f!vl$!s%%WQ7Gg02QlS<kg02RXS<lQ1Bg02SAS<m!s1&j!sR$d!w\+ng02TKS<o!s>$K!s%-LO1O1S<pO1S<q!sS%rO3Q!s{$Q!sV%<qO2S<s!s4&1LO2S<tO3O3g02U4S<uO2!tf%Q<k!s_'r!s/'m!s+$n!sq'pO2S<vO3S<w!t20!yo+S<xQ!t+%O3Q!t%%!#S}$!#r=$!#kU&HQ1B!s+1IQ1Bf3O2f2!#ks&O4f3!s2-!#l3'O4!#ZoB!$%uC!#b3'!&j~$7O2S<yQ;!$?5,!#[W'd!$'WZ<y!srh!tp%6O2S<z!u/,<yQ<3!t|i<zQ7wg02;^S<{Q1BQ;[Q13!&}o$3S<|!t23!$-a9!$-4H!t0,;!u4+O7S<}O8!s$%!#YT@!s+$Di2V4__x!#5Q$VQ!|k,!#^3'f!$V<%!#yG$rf3O2S<~!sG&3Q1af4!#dz&1tf4!+3w/rf4O2!s=%<e!#3u2!s+2!&p&'!s+$V!#[+'LO2S=!&p=3d!#8t%Q!s-&MfLO3O3S=!&Jj$=!$%|&=1O2S=3f@fAfBfGO7!#[v$i2W!&p1%!#\/$W!#\/?Wi2X!sU&!#bh$X!#\F-O2O2S=4!#9z-<\!#9N$=5!#9r$!vr&Z!#9o+1f0O2S=6!sF&!vk$2f1O3S=7!#6K%=8!s>&1f0O3S=9!sd,2f!uM$:!sd$S=;!#7f%=;!w]'f2O3S=<!s>%g02U`!t@%f1n20!#L>&!%a9$000i2Y1m!xp$Yi2Z1n!s1$ZS==!u/&=8!wZ$Y!s+$ZS=>!&tm0f!$$D&EfD!#=I%=?!&vh%S=@!#>Z%!s9$O3S=A!$~8~gQ4hfJfF!#L0~!#L0'KfGp+01a!#L05g!#L0~!#L0Rkp+01jp+01ip+01hp!$HV9a!#L0+^!}#3]!xR&!$,H&FfE!}#%B!x_%!+-3'fEO2O2fE!#L0H;_Q6j!#FB$!%[1:!~#&B!#GB0!#It'cO2S=D!#GO=p!$G&%=E!$FI'!&8N'!%4f1!se+6!#K,%=!'Ij3_O2S=GO2S=!'Ij%:!#L6,8PQ<U!#L6G6L!t/&I!u@,dO2S=!$H49!#Ck$k!#L60!s`+bO2S=K!t24N!t2&LQ!'ju/!#P@$S=M!#Le?!t\$N!#LeS^!#Le-S=!'o;&Q!&%%:1aQ=N!#Lh3!%&H'!sZ8=CO!#Mh-<T!#Lh-JQ5xp!&\g$Up+01f!#Lh-!#I7+k!#I76k!#I7/=P!#I7;k!sW-!#I7-k!#I7?GO4Q=P!#I7%l!#I71l!#I7,_!#I71_!#I74a!$#LGp-0!#9s&!#El1v!#El3xO3Q<tO3S=Q!#EF3!#ED>J!#E=/!s22!sI%!s8%f2Q;Z!xM$!#EJ^<yQ7XQ7[!#C6gy!#F>3}O2S=R!#F>q=R!sr&S=S!su'g02V@!s`7f4O6S=T!#CJN[4__p!$A\$[!xa-!#>|$Q!+Ns$!#?I$Q1af1!#CW0!}^$Uf5!#BtE[!%}y$=3Q=0f7f@fA!$OF%!$KNI!s-$!$JH$K!s2-!s8+!%~A,<X!%3>$!#VE9Q<^!sF$!#U]9_!sc%!#UJ5`!s]/0Q<\Q!#CA,=5!s^%!#C61=6!&y#&VdS=VQ=7O1!#C'&WQ=VQ=9O!#YC&=:!sR$S=X!#Bs&X!sH$<!sY'g02W=!#Bl>!#h^$!s+$0S=!#YY$BQ=!+?B$=!s+$0S=ZQ=@!t#$A!$8G%<Q4MQ=EQ!&%3,!&%'7g!&%'/!%~N9!#6m%!%/%'KO2O1S=[O2S=\!%72'=]!&$95^!%}1&!sD%!&$97JO2S=^!&$9$=_!&$9-90Q!t/+!&#i,=^O1S=`!uN,5d!sN,!&#i0=`O2S=a!&#i==_!&#i$Q93!t#$!&#d-fQ=O!v=,f?!&#d4=E!&#d2^!&#d0=EQ94O3S=bQ96Q=E!&#Q2Q!&#L'fQ=b!#8{'98O5S=cQ=a!&#@+!s5$!&#@/!#GXyKfG!#GX~!#GX'LfHp+01b!#GX5h!#GX~!#GXRlp!#G]4!#lq1!#G]$!#GX+_!#GX2^!#GP%KQ1XO3S=d!#GO$e!#GO'FO2O2fFOMO6!#DY;!s+%<TQ7i!#GL%!%gG9!#GL%d!#A~/S=fQ!#E$'!s]+=!']2%=gQ8f!#G0'!%:o0!#En&!#Fw+`!#CW$h!#Ft%!%Fv'=Q8gQ!#Dz$S=i!#FwD!#Id$S=j!#F=+eO2S=k!uN9!#AS,!#DM+!#If'=FQ5DQ=L!#FH?!t,$!%GoT_!#l/6!#Kk;aQ=!%Go4!%Kx?Q=e!s~,!#JX,S=m!#FH$KQ5zp+01J!#FH%g!#|P'9=Q!&0G=!xc/=gQ=\!xR-!wh'!t2,9D!t28O7S=nQ9GQ9HQ9JQ!&-M3g!#5D&G!&-M3=[!uc$\Q!&-=,Q9NQ!&-3N<UQ8P!v9%:!'a5:!#W$,!$VY&HfG!#QL$o!{n2pQ!yw+!ss+=h!zI&qQ9U!vB'!$s<1!ze'!{n,a!{n%r!{n&!%[R'=Q8^!zH&S=s!%ByD!~-%S=t!{n,fO2S=u!ud9!{n%m!{n2!xU+I!{n$!'F3$=v!{q<!t0$w!%Bv+=x!tl9!{t5`!{t6S=y!#4><aQ=w!%Bv1=z!#Sy4!xC=!}:%=!,8y$={O2S=|!|=+!#3y$S=}!uh%~O4!&/6$LQ9]!{>%!&/H&h!&/H3=nO2S>0f0Q9_Q>0O1O;Q9eQ!&+x~Q4hfLfH!#<R~!#<R'MfIp+01c!#<R5i!#<R~!#<RRmp!#<W4!$&J6c!#<R+`Q={!#<,'GO2O2fGOMO6S>1!{-6!~S/=q!y}&!#FQ'L!%[Y0;1Q=sO4S>2Q2UQ=~!#5u$L!#5u%K!#5u%h!#7%+kQ!&'11!s`%!t=&vQ!|i2=yQ8JQ!{h'!zv%O4S>3!t5&q!t58O7Q9sQ9tQ!&%IU=MQ8!'TX$!%]<;!#6A-M!#fK&fHO3O3S>4!#:j0!#4G'!sp+=r!t+%!vw2M!vw2`!td1t!#6O2!-Z+$5;!#6{-5=Q8f!#4~%O4S>5!#6LA!#8z%S>6!#6L+gO2S>7!uo9!#6L$n!#6L1!yC+jQ5DQ=I!tJ%8!#6L;!t0$9!#6L+>:!tl9!#6L4a!#6L6>;!&&,>>9!#6L1><!%W-7!#6L=`Q>4!$'N$S>=!#6I'!#:T$S>>O!#_&'M!zN&L!zN&i!$=o5!&&i2>1Q!{3BQ:4Q!&#V'!sR'!%z}%!$,\&=|!&#T&>?!%mD7>@!|7;:DQ:EQ!%}2:!yY/>8Q!wq2>;Q8JQ!vp'!v%0!$>8$!v$=!$>8&>?Q:HQ!%|i3>@Q67Q>?!%|i5:JQ!%|S%>?Q!%|S/!v+'>=!v+&!$>20:!$1&;p+01b!~#&OQ1o!$1-'!sm-!#q1~fP!#6V%!#;'~uelfQf!$7?%!#;'4m!#;'~!#;'Q21p+02!yX$op+01np!#qE9g!#;'+d!x?3c!x?&PQ2DO3S>AO3O2S>BO2Q2LO2fK!#pyH=IQ9U!~R%!%8|:!tG%>AO!#py8iO2S>C!#3w=!u5$!sa+!#8g2P!#8g0!s}+aO2S>D!u$650Q8!&O>%>E!t63e!#9,+!$=S+=Q:^Q=tO!#q9F8!'%b$S>F!tY,jO2S>G!v;92M!x?$!#q99hO2S>H!t24!#<o%5DQ>6O!#Q[>!tH$I!#Q[Sd!#Q[6!%<Y=>I!#Q[3!$CB?Q>BO2S>!+`+&Q9yQ=jO!#p},PQ!%}V$O!#5w%l!#p}-i2\2K!'?c$\!%}V+!#4l?a!{S&NQ1Y!#4l1S>K!$>v/!+N,%!s1$!#`'%8GO2S>LO3S>MdS>NQ>M!#gb%>!$e7$!tP'!$?#1=!#=W%Of0O2O1S>P!$>c1|!#h+,!se/!v8$!$~8%>Q!$>h->O!t?2!%L[%O1S>R!$>m0=2Q<a!s+$bQ=!$~\+22!#tR522!#tR/>S!#tR:22!sW-!#tR,22!#tR?NO4Q>S!#tR$23!#tR023!#tR,f!#tR1f!#tR4h!#tR6<dQ<gQ<hQ!$=A6Q!$=:/!#ta1s!s/'w!$:u%!#tSA!#s|%!s632Q7J!{_$!#t4A!#qa+!$:zc=RQ<3O3S>T!#sZg!$7e$!$8\3!$7`&!#s:F!w%&;hQ!#s+'af2!$7/,!,D$+<~Q1tf3!$7$>!+#~3!//V$!~81!-Pv'Q2x!~8%fKfLfQO5!#sI,!$6GA!s+$!$6<4>U!}S2=!}K,V!|z$g05YbS>W!}y1!to1e!to&RQ2!#4%%!$q]$>XO1S>Y!$6i'2!sc7f!sc&SQ2]!sc0Z!#sw%!{c$!sd%>!#u2$S>[!t],>ZO1S>\!~w&!#s/$6O`Q>XO1f0O4Q>[Q=YQ=Zf!$:j3g!tI&TQ2`!$6>%>]Q1|f1O3S>^Q=V!#5}%!s<$O3S>_!#s:-!#<@'iO2S>`Q!&`I,!#sG622!#sGVR!wS%aO2S>b!#sG'>c!#sG5i!&`z&!sD%!#sG7QO2S>d!#sG$>e!#sG1!t/+!#sG,>dO1S>f!uN,5d!sN,!#sG0>fO2S>g!#sG=>e!#sG+>d!#sG/21!uB2!%Rc$!#sY,I!#sY4>`O2!&cg+!uz-!#sY&>`!%qe$>hQ96Q>`!&c[+Q!#sY021Q>h!#sY0>iQ>g!#sY+!s5$!#sY~!#sY&V!xb%!#J$~fuelfWfSp+01m!#J$423!#J$~!#J$R7p+026p+025p+024p!#J<9m!#J$+j!~H3i!~H&VQ2gO3S>!%I'$>k!#^R'!{~$lO2fQ!#^U$m!#G#;!s+%>FQ;!':P%>nQ!$93:!#J5%jO!#J58oO2S>o!#Ds=p!#F^&pO2S>q!#J;7V!#3#$r!#J>%S>sO4Q!#Z]'!t&2:\!u&&!#\;3k!#8^$u!#J7$!#jk+=!#JC,0Q9y!sf&vO4O4S>wO4S>x!#JNA;1!s[&y!uq+20O2S>z!vT9!#Ai$7!#JN/S>{!vV,nO2S>|!uR4Q!t5&}!$<d/:!#Lw&~!#Je>!t_$?0!#]%+?1!uC9!#Jh4j!#JhQ?0!#\~1?2!#_&-!s]8>kO2S?!'x;&!#K@+50!#QQ&S?4O4S?5O4S?6!#K&&V!&>q%U!#K&$22!#\@'4!'%B@!s%%!&`'3!&0/5?!&<64?8!%~k%?8O2O3S?9Q9>Q!'%'-!,4_-!sg$!sM$:Q!&/j$5S?;!#gG0!yx4>{Q!xo+>}Q>bQ!xM%S?<Q?1Q?6O4S?=O4S?!uv$!-t3'!&^L0:<O1S?!&<9-?@!vM8O7S?AQ!&#q-?9O2S?BO!&/H1>O2Q?B!&#q2?9O!&#q?!ue$O4O2S?!&_8&WQ5Y!s^%?CO3d!#y=322!#;$&pQ9c!#y=0>a!y1$!#y=<?:!#y=C?!y{$!yo%DQ!$#J:!#i}-WQ2kO3S?E!#5C0!~C+!sg+>u!s~&F!#4y2W!#X6,S?GO4Q!#Uo1!#3H&!#4e+lO2S?HO2S?I!#4h$!#i/+=Q>D!y,+!+lkD!#7u&?!+lk+2!y%$!+lk>28!#4T0?MQ!#7w'>tQ5DQ>}!#3}?!t0$!$Ic+S?O!tl9!#3}4k!#3}R!$Ic1S?P!#n[7!xN:!#5@$?EO3O2S?!$oh,<VQ>vO4S?RO4S?SO4!#yH&W!z`&:>Q65O3!}>%!#yS%23!#yS3?AO2S?T!#yS$?T!'%p$!#j?$mQ!}}'!}V:!&>;B!&5=1!#5:7!s/2!s%+~!#542U!s3/V!sD1O1S?W!s95X!#5g&X!#5@$Y!&Jw81OQ!sd$!&>h+!&nN-!t:$!sA&!'As$?UO1S?Z!&O-%?!+nN$?[O4S?\!%32A!#@C>aQ>kQ1d!ut$5!u7%]O2S?^O2S?_!~9-oQ!#?S&>wO4S?`Q2UQ!#6u$a!#6u8EQ!#6m0b!#6m9!#6j0YO2S?c!#6j1?@O2Q?c!#6j3Y!#6jA\!#6j'd!#6j/YO1Q?d!&?4P!#5q$:z!#5>$!#4`&!#3s6!~w3!#5O0!&$9$2!#33%S?eQ?OQ!|Z%!|X%!vG%V!vG&3!#s\5!&?E$?3!&S[+?[O3O3S?fQ?_Q!&?K$?!-T?2Q?3O2Q?]!~,$?_Q4a!si$Q!sc$Q4\Q>k!sD%!&?I+>mQ!xL'!x,:!&HY`!s2%}!|K,g!|^5h!s95i!|q'i!{l%j!|q0!&H[-!sd$!&H[8!t:$!|q,;y!|i&!#Z|$S?kO4S?l!|i0?!,2L,!#?c$!y=5!#De9!s|$2S?m!#7d,!#D:&?5O!#gP'V!%}L%!#?}7n!|91jO2S?o!|93bO2Q?o!|94j!|9Bl!|9+p!|90jO1Q?p!|9W!v-:Q?Q!y}$S?q!#<</r!|e=!|2%!t0/!&Hm$!#:t&?R!v_,W!v_&!|NE>p!|N-k!|N%sQ?m!|N's!|N3>pO!#a3%2Q?mQ4a!si$Q!sc$!#W9%!xW&6O5!&Aw%>mQ?n!#YX%2rQ!&Ap|Wf!&4r~!&4r+XfTp+01n!#VH1S?tp+024!#VK~!#VKR8p!#VP42p!#VP5!#VK+kQ?!%84+RO2S?uO2S?vfROMS?w!{[9!zy%!s2&F!&B&,!{/F!#3;=k!z&&!#38-!{W-S?x!{ZG!&C#&!zA&d!zA5!x$'!uUK!tw,fW!tl%!ud:!sY&!#;T1d!#GM&?OQ!u9Q!#rQ'7!#rQ67!#rQ/?y!#rQ;7!sW-!#rQ-7O!#rQ>SO4S?zQ?y!#rT%8!#rT18!tE%{!#rW%k!%`v$?|!#rZ+k!#rZ4m!%`v6?}!%Zm9!#rK,=Q!#r5;L!%,C`VQ7XQ!%h7+!%%{'!%,xKV!%i,%?]O2!%%i+!#p~N!#p{&<5!$e%'!#q0%!sz%!#p`<!#L,'20!#Q`%!$vP&YfXO!%{M&!~<%XO2fNO3!#pe,!%]1B!#m6%lQ?^!#z_'?uQ!&Eo|XfT!#7z~!#7z'YfUp+01o!#gD55!#7w~!#7wR!t`$!#7|13p!#7|5!#7w+l!#R62k!y#&XQ2n!#rf%?~O2Q2tO2S@0fS!&FGF>vQ<V!#7<$!$PY9f0!#@k,Q?!%Y?3?!'G-&!sY-X!#6L/!$2a0?!,9p3mO2O2S@1!#XY%!u%'5=Q=K!#6a%!#XVC!#[=&@2!t+%!vj$O2S@!,\,9!#5A$9!#XV/!#8k+!#ZP0!zz$2Q>tO!#Xb>!t<$4!$1HSl!#;b4!sT:Q@4!$1C3!#jP1!sZ2?~O2S@5!t%'!#\G'!#:I&X!#:I%W!#:I%4!#:I3!%n$,?u!tx$!#5,'!zX-f0!z5&!ziE!#zY&!&SY-3S@6!xq%7O!%nh228!#;h68!#;h/@!%u~;28!sW-!#;h-8!#;h?TO4Q@!%v%%29!#;e1!yJ$!#;b%l!$/;1l!#;_4n!%}5L!&Yv5L!%}8I!uQ$!%|\+!#:^&<!%CS$7V!%|}$!%|dI!#:a4!xZ%!%=6$1!zo&f1O2Q!%|k+!$+?1YO2!{{&!#:5M?QfH!%og'?v!#ai+!#`_2!#f:&!s-%S!yd1!|0$!'+p$BQ@7Q!#:t|YfU!#:t~!#:t'ZfVp+020!#:t56!#:t~!#:tR:p!#:y44p!#:y5f0fT!#:<G~Q>D!#4k%!$TI9!z,%T!#5m0!#8D'!sY+@1!#:D-3!$E-,>!,vw0!#97&!#:=+!'2&$!#::$!#:i&5=Q=D!#8`%!#::DV!tJ-!v,$!#8m'!#:47:!#:40!#<a'!#<$'2sO2Q>y!#:,?3O2S@9!#:,Sm!#:,M9!#:,4H!t0@!}}1l!#FO&!s-&UfT!}w-!tN&!#>@,!#:R$Y!#:R%X!#:R%5!#:R57rp!#BB95!zQ<p!$&t0!to%@6fS!#U~&!$N;,p+01f!&Z@%!&[o7Q?Hp+01]Q@5p!&[u?p+02!y%$!wz$:p+01VfRp!%x6'fKfJO^Q@0!,#Z$]3DP!#I^$]Q?q!&X=,>aQ;cfRQ!#O>2?{Q?|Q!#NF7;gQ;if0fYfOO!&U4QQ>rQ;cfV!t=W]fPO!&VKa212\!s+$K!s2-\!s>1012\!#aj%>K!%0t$!$IU:>P!%291!$I3->Q!%29-!$Hs->R!%290=2Q!$?>,>V!tC&!$?%&>!+3&%!s4&Z!$=P,!s:'!%cm$S@!$ZV&>\!$>J,g06PA!$=u+@:Q==Q=>Q>^Q>_!%LQ~gQ4hfUfQ!#;0~!#;0'!{c&l!#;052!#;0~!#;0R!#3S6!#3I8!#GL'i!#5V2h!#5N&!s-&QfP!#G3$!+my$@<!#U7'PO2O2fP!$ZVH>E!$4%&!%%-+!#7/7@;!#7c1|!#7c8>`!#73&!s6%!#r^'U!$Z?0!#}'1>}Q>q!$6V%!#ja'=Q<SQ?4!#;}>>t!#_L+!#;e76O!$YI8m!#;+'>~Q5DQ!$7T$!#;g:1oO2S@=!#;gSi!$$OQ@=!#;l3!%014!sZ/@!,mc,;`Q>F!#;D-U!'In%T!#;D%1!$Y5-!#MK+6!#MK66!#MK0>!#MK;6!sW-!#MK-6!#MK?RO4Q@>!#8[%7!#MK17!#MK,j!#MK1j!#MK4l!%K4jx!%K7,!%iQ8!$U\92!$Ul4!$U\G!%g8FE!wJ+?Q7X!&Vl,!$U<A!$V`a!t<%!$VR4!%IrN!s+$!%Ij30Q1|O3Q=UQ!%Im,3!#yv%!%I`N3!$U\3o!#5s%\Q2|!#DJ$f7fLfM!%J#U!#>rG!&n,9!sJ%!&nc7!%K%D!&o%L^3ZL!sC%^i2_3ZL!&JA$_i2`2Z!t:%`i2a2F!&oO$a!s+$Si2b3RD!u[%b!s+$!&o[nP!&o[=:Q;nO3S@@O2S@A!&oV&W!%+e~!%+eR!#HE6Up!&}+6!#=@'N!zC3MQ@@!#=&$BO!&oV8@AO3S@!%[n$@C!&oV0KQ8!t:2!&B2,!tX$Q8Mp!&~'C!&oj$Q8VQ7ef~!&B_+!tb%!#=n-@!tU$8QQ2OQ8WQ2R!,9$&OOfyQ4@!+jG7!&obBi2c2d!s8%c!s+$8!%Pc$!$Zj$;!{D%21129!-ZG&!s+%M!sM>fgfEfAf5f1O5Q5]!zmhD!zm7p!-Mf%@D!zb'K!zb~!zbT!&HK6!,W87!zb,B!zb3!y5%!$og%!za8DO3S@!/{Y$@EOMf0O7f0i2d2HP!wp$di2e3ms'!s3$eO:i2f3_H!#SZ$f!y3%!x:&201100001012!s/$!%VD%!#5F$2!sLCi2g4DPOS!s4$g!sTEh3_H6!s3$h!sS'1!tO?3!tuH4!tGEi3_H5!s3$i!sSEj3_H!|:%j!sSEk3_H!|[%k!sSEl3_H!}H%l!sSEm3_H!}{%m!vKCi2n3_H!s3%n!t$Eo2_H!s2$o!sR?2!sR$p4ROOM!sT$pi2q3FR!s3%q!s+$5i2r2H!#??$ri2s2H!wY%si2t4RDO!s4%ti2u2f!#3s$ui2v1F!s1$vi2w2t!x~%wi2x2t!wi%xi2y2t!wH%yi2z2t!w#%zi2{3s4v!s3${i2|2a!{:%|i2}2a!so%}i2~2a!so%~i302a!so$30i312a!so$31i322a!wO$32i332a!w-$33i342a!vE$34i352t!sJ%5i362t!sJ%6i372t!sJ%7i382ra!s2$8i392d!}%$39!tL$6i3:2dp!s8$:i3;4file!s4$;i3<1r!s1$<i3=4rsa!uK$3=i3>2t!sY%>i3?2g!s2%?i3@3sp!tD%@i3A2lo!s2$A!t8$Yi3B1s!s7$Bi3C3m!xY%3Ci3D4s0st!s4$Di3E1!wK$3Ei3F1k!s1$Fg06PcQ1UO1ei3G7GZFREAD!sB$Gi3H4ZRI!x4$3Hi3I4ZRD!s4%Io").
Qed.

End CaseR.
