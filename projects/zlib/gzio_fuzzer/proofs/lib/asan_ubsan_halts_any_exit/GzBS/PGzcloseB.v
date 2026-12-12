(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_defs I_lift.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRead GzWrite GzClose GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzR Require GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB GzKeepB KitB WalkB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzLibContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzCreditA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import GzWriteContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import GzWalkAS GzCloseContractsB.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_PGzcloseB () := KReplay.lz_vm "#%:GI47Corelib7Numbers7BinNums1Z00I45stdpp9bitvector;definitions2bv00K!sg=N02!sD=8positive!sKI3C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!swG1!up,4Init9Datatypes6option00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_iface3rts!swe3GzB<GzContractsB5env_A!t#e2Gz;!s~-5ownedK!vAC2I!tGg6GzDefs4gzst00!w^25Logic3and!sA:2eq00C!zg@7Z_to_bv!wFv4TP_A!tf,5Lists7ListDef6Forall!u/4!vg,4prod00C46Std!sf+4List2InK!s]A1C!sF;3fst!sC=snd!{Ap7rt_live!u<74incl!uu<3nat!|vr9rt_frames!yD3Peano2le00!v9<6length!sF23Nat3add!|tt7at_file!zVfLib6ImageA5bseg!#3qi?GzLib!{T,;errno_cellAC5!x\&6ZArith6BinInt1Z2le!sB<3sub!}bA;bv_unsignedK!#5,sgz_fn0=!w7i2FP4frm!#8vqART!}Tqcall_ok!uji4Exec3evtC:!suc4GzBS9PGzcloseB7!s/&8gcl_postC!#9Rm>Z_STREAM_ERROR!w#p8entry_st!#AA=Z02!#3Ds3gzf!s{h9GzEnvLaws8env_laws!s~r;law_mem_inv!t%r7law_stk!s}r=!s}%ack_sep!w,slaw_perm!u'wown_write!u'xush!x/wpo!w&s?law!#>G$_local!t,r>!t,,refl!u3}trans!u3}mono!u3}above!u3wclient!}Qv@!t+-!|Tj3Lib3Mem7!#5Wk3Lib5Frame3!#5Pg!#:k,6rt_sp!#HaqSTACK_WIN!#DF<!#H,g!#='-RT_!tE$!s|p:U!uA%TOP!uA<6modulo!#>K?1!#G&@D!#G&,_in_rang!#Gz<2lt!suA:bv_!tc$us!wG=powC!#T$7not!#Yr:?!s<2>Riscv!#Z9+wview!|Om2wa!#UX9x!#PSf!t5'3mr!#XHD1!ynp<af_sp0!xW&!{npSEGTOP_A!#TK'9micromega;ZifyClasses7rew_iff!{==of_nat!smB5mkrel!sk34Znat5Nat2Z6inj_leK!#Zh:1!t/B6mkapp2!t0+5!t/$8PeanoNa!#TY+!tP=7inj_ad!#Pk{G!t#{T!uK>9is_nonneg!x/<>pow_po!sN'!|X84True00!sj<:pow!sf9!|0,:comparison!sp>7!sL%e!#]y<list02I!x}5:ZM!y0,!s|$!w'$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2K!#]{?!sEB1!u2N1!vRB!#iP<!sF%!vF76VarMap1t03!sD@1!sD@!wt7!sD,!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!u`8!t|35!sJF4K!uHL!tA77EnvRing5PExpr!wd8!sI2!slF!{dE3Op203K!vaA!vAG!u#F4!x7<8B!sm&!sH6!|+-CZ!sT$Checker_sou!xl?bool!#te-!sF81!t@A=!t@0!sR6!{\&4fi!#k2f3Lib6MState<!#DF'li!#\_@3!xSI5!wgE7!#Mzg5GzRel7gzf_re!#S7h!#;k2o!#[Lh!#aj%=GZ_STATE_SIZE!#GC78eq_ind_r!xRfGzB4KitB:keep_intro!s|n4ke!#S2f!#Q0+:munch!#XKi!s},5!s}$!twpwmono!twuw!#Y1h!sx,9stk_car!#vG,!}I,!#G&-;!#Hz%_rev!zU9!sC%fl!soB3inj!sI68ZifyInst7Inj_Z_Z!#IkDap!ysj4Step8rw_cellsI!v}iCells4cell00K!syt5!#8/o2MS!yko3mk!#oTe6Common8PropExec7seg_rom!#9YH1!uGi3TacA!y0'_split_CB!$$u<!zRl3Tac;mk_CB!tJ%!vnu6v_addi!#Ze@9bv_!#{^%!$6UC!#\OB!$/7%_obligation_1!$5x@3Sem5alu64K!sN@5Instr5aluop01!$6tH4sext!vtu8alu!vv%!xuh8StepFast;sf_evt_step!v'Hinstr08K!v'Itree02!sSO1!#`/Y:fetch_wo!#^/=!#G6$2!t0Z8is_ecallI!vFM0!yKBDecodeC:d!s-$_any!xNr8sf_congTK!ukY>machine_result01I!snY=!sn'state00!z&N7!sRHmsize04!xJZ<write_to_mem!#6hiMem3le8!x?r@sf_install_store!#5t@6bv_add!v5K6BvBase=Z_to_le_bytesI!#6KC4cor!xCD!sO,1!v2v!v&$8_direc!$>-,!$?k1firstn!sE;5skipn!tkr=sf_addr_ztobv!#N9;!#{bi!#9-29b_add!#:2h!#FR'D!#Tg'!#<j&!yy$!uP67f_equal!sC86eq_sym!#e-;9add_assoc!wYr6!wY$!zDs7sf!#NXm!w/$7zhand!$AKj!sy$5zsiz!swj!#JX$:!#FC%!s}l!tv$>!#GD'bou!#\gj3Tac5dfac!{tp!$%B%!#41$_cbytes!#NYt1!#sn7!#oL$1!uEn!#K],!uF$!$Adj!uB%5c!z=s6!w7%!z9x!$/\m!t{%8cell_upd!t}n4ztg!#zjB9and_morph!#z2Beq_iff!|}jMem:!$PU$_!#A@k3Tac?!|y&tx!#b;$K!t$l4ib!#p?$!|z63and!#UWn5ib!|ll3Tac9!v4+!#o3E6!$,U8or!$\I95False!$,rj!#Zo$6inside!uxm4zins!sum=!#g>$!#J:$h!s~m:zin!#6]%!vmo;!#gD$!$=AnTac;stk!uyn!$Y@<!#jLs=disjoint_fro!#O<e!$3Q-af!$C]$!s|p7a!$BL$K!}Q;!$6hp=!$Dh&tatic!u@qin!$d5$!s{o9in_f!w<u@!s}+_shadow!zBo7out!#5:l!sz%<!#4E%eake!#Qde!#zn'5fp_of!#92E7!uDo6sub_f!#wvo?stk_of_!#CN&!#\[M5!sRG;branch_cond!#g>J6bv_eqb!u]i!#`m3!#igE2w0!tKr<sf_!v$&pc!w&N6!tVr?!#^Q,load!$IxDextrac!$,J>N!#hWL!#^r%@!#^m&_to_word!y-I9bvmap_set!v4vload!#^R4!#Yy1!$1Mk4Step@!#[Y&lit_sel!$Gl<7add_0_r!#cGEnd!sKE!$NZ=!{k/!#I6i!#{$%6ret!{cQ4!w2jExec8evt_don!$\Eh!$w4/gz!$n6i!$~d38ERRNO_IV!$pD{5gcl_!$o>p:rt_after_f!#mxY6ms_mem!$OS9x!#Caf!$8T2keep!$X4<7l!$f,m!tF/9!tF$_ni!t%u8res!$~d$!$ZZ;opp!tEt3gzw!{pi4KitB6gzw_wz!$?SD6!#AKn9stk_merge".
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(* B twin: the UBSan alignment arms' low bits. *)
Lemma land7_mod_b : forall x, Z.land x 7 = x mod 8.
Proof. intros x. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.
Local Notation wz := (Z_to_bv 64).

(** The (zero) shadow byte of [a] in memory [mm], from [acc] over the state block. *)
Local Ltac rd HACC mm a :=
  let SH := fresh "SH" in let RD := fresh "RD" in
  pose proof (acc_zero_byte mm _ _ a HACC ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound a 8 ltac:(lia)); lia) ltac:(lia)) as SH;
  pose proof (bytes_at_ov_read bsegs mm _ _ 0 1 SH ltac:(cbn; lia)) as RD;
  rewrite Z.add_0_r in RD; cbn [firstn skipn] in RD; clear SH.

(** The shadow granule bound of [a]. *)
Local Ltac hb a :=
  let Hb := fresh "Hb" in
  assert (Hb : 0 <= a ≫ 3 < 2 ^ 60)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; split; [apply Z.div_pos; lia|];
        apply Z.div_lt_upper_bound; lia).

Section Gzclose.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Variable gfuel : nat.
Variable pc_of : gz_fn -> Z.
Variable stack_of : gz_fn -> Z.
Hypothesis Hpc : pc_of FGzclose = 0x98788.
Hypothesis Hpcr : pc_of FGzclose_r = 0x8cfd4.
Hypothesis Hpcw : pc_of FGzclose_w = 0x9b4ac.
(** gzclose's frame (16 bytes) is popped before the jump: each arm runs at gzclose's sp. *)
Hypothesis Hstk16 : 16 <= stack_of FGzclose.
Hypothesis Hstk_r : stack_of FGzclose_r <= stack_of FGzclose.
Hypothesis Hstk_w : stack_of FGzclose_w <= stack_of FGzclose.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Hypothesis Hlaws : env_laws bsegs addr env frame client.
(* B twin: the both image's UBSan arm checks the handle's alignment; every owned block is 16-aligned
. *)
Hypothesis Halign : law_owned_align addr env.
Hypothesis Hzrd : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law bsegs addr zri iblocks.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variable fk_of : gz_fn -> nat.
Variable cr_of : gz_fn -> Z.
Variable lv_of : gz_fn -> nat.
Hypothesis Hfk_r : (fk_of FGzclose_r <= fk_of FGzclose)%nat.
Hypothesis Hfk_w : (fk_of FGzclose_w <= fk_of FGzclose)%nat.
Hypothesis Hlv_r : (lv_of FGzclose_r <= lv_of FGzclose)%nat.
Hypothesis Hlv_w : (lv_of FGzclose_w <= lv_of FGzclose)%nat.
Variables (rd_eof wr_ok : St -> Z -> Prop).
(** The write side's credit terms (GzAW.GzCreditA). *)
Variables (Cc Kc : Z) (phi : DS -> Z) (PHI0 : Z).
(** The two arms' statements. *)
Hypothesis HR : gzclose_r_stmtA gops pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
                  cl_live cl_frames RT nstep fk_of cr_of lv_of rd_eof.
Hypothesis HW : gzclose_w_stmtAr gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env
                  frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of Cc Kc phi PHI0.

Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzf := (GzContracts.gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation atf := (GzContracts.at_file bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation res_file := (GzContracts.res_file bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).

(** gzclose's result relation and post at runtime state [Σ']. *)
Definition gcl_R (file : Z) : option G * Z -> St -> mem -> word -> Prop :=
  fun r s' m' a0' => res_file file r s' m' a0' /\ - 2 ^ 63 <= snd r < 2 ^ 63 /\ fst r = None /\ errno_cellA m'.

Definition gcl_post (Σ' : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St)
    (m : mem) (lo : Z) (file : Z) (r : option G * Z) (s' : St) : machine_state -> Prop :=
  fun ms' => gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
               s11 c s m lo ERRNO_IV [] (fun r => owned (fst r)) (gcl_R file) r s' ms'
             /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms').

(** A callee's post, from its entry memory [m1] (gzclose's frame store since [m]), as gzclose's. *)
Lemma gcl_post_of : forall (Xc : list (Z * Z)) (Rc : option G * Z -> St -> mem -> word -> Prop) (file : Z)
    (Σ' : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s s' : St) (m m1 : mem)
    (lo : Z) (r : option G * Z) (ms' : machine_state),
  frame c s s m m1 sp [] -> (forall x, outside ERRNO_IV x -> outside Xc x) ->
  (forall m2 a0, frame c s s' m1 m2 sp Xc -> Rc r s' m2 a0 -> gcl_R file r s' m2 a0) ->
  gz_post bsegs (env_A addr env cl_live cl_frames RT Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    c s m1 lo Xc [] (fun r => owned (fst r)) Rc r s' ms' ->
  rt_after_f RT Σ' (bv_unsigned sp) lo m1 (ms_mem ms') ->
  gcl_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file r s' ms'.
Proof.
  intros Xc Rc file Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s s' m m1 lo r ms' Hf1 HXc HRc
         (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 & -> & Hfc2 & Henv2
          & Hfr2 & Hkp2 & HR2) Haft.
  pose proof Hlaws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Ltrans & Lmono & _).
  split; [| exact Haft].
  exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F2, fc2, m2.
  split; [reflexivity|]. split; [exact Hfc2|]. split; [exact Henv2|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hf1 (Z.le_refl _) (fun _ _ => I))
                   (Lmono _ _ _ _ _ sp sp Xc ERRNO_IV Hfr2 (Z.le_refl _) HXc))|].
  split; [apply keeps_nil| exact (HRc m2 b0 Hfr2 HR2)].
Qed.

(** NULL: Z_STREAM_ERROR, the frame pushed and popped. *)
Lemma gclA_null : forall (file : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT),
  env_A addr env cl_live cl_frames RT Σ c s m (owned None) sp tp lo ->
  atf None file s m a0 -> errno_cellA m ->
  lo <= bv_unsigned sp - stack_of FGzclose -> frm0 fc -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  evt bsegs (gcl_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file (None, Z_STREAM_ERROR) s)
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
              0x98788 m).
Proof.
  ltac2:(KReplay.run1z (kr_t_PGzcloseB ()) [] "#/`/p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3p'4g0000S10g000NS11g0011S12g001OS13Q!s%1g0024S14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q!s%|g002YQ!tt$3ES1<!tk$!tc&=O1S1>Q1;O2S1?Q11Q12Q!tj%@O1S1A!sf%3jS1B!sD'6!sa%CO1S1DpB1!v2$Ep,2Clp,2StQ!v?$4Lp,2RTO1g005]S1F!sB$p,3ptr!sR&4addrp,3envp,7cl_livep,9cl_frames!sh$f0f3f2f4g0076S1G!si+DSp,2ISp,7dblocksp,7i!s0%g008MS1Hg008o!sW3O3S1IO1S1JO6S1KfTfRf1O@g00:BS1L!t_%f4f3f5Q1KfUfSf2O7Q1Lg00:]S1MQ1;fSg00;7S1NQ1:g00;]S1OO2S1PO3!sP%=5S1Qg00=VS1R!tQ%Q10O2S1SQ1Sg00>6S1TQ1RQ10!s?&Ug00>MS1V!s9%!v?&g00>mS1W!sj+f0O3!vu$?JS1X!s=14S1Yg00?gS1Z!v\%2O2O3i202pnpB0120Q1K!tr'A<S1[Q1U!wD,f4O1Q!sa'1O2S1\!sS$Q1[!ty%g00AUS1]O2S1^!wr/f4!tb$B4S1_!se+O3g00CKS1`g00CeS1aQ1UQ1\O2g00DES1bQ!s9$!tO1O2!s<$SQ1KO2S1cO2!s$,g00D\S1dg00F5S1e!yl1!y%+!yq'zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&!y^5Q1JfXf4f6fNOCg00GHS1ff7!u`$HjS1gf5g00IFS1hg00IcS1iQ1:fXO2p,8stack_ofg00JMS1jO1!u7&KfS1kf:!sl$M4S1l!vN%6f:!vN$NES1m!s9%7f;f[f8O5g00OZS1nQ1eg00PiS1of8f]f\f[fZfVfUfLfKfJfIfHfGfFfEfDfCf;f:f<f9f^Q1VQ1BQ!{]%p!yu$Jg00RKS1qO4S1rf:OHg00SfS1s!s}+YfXfW!t'$TfSfRfQfPfOfNfM!t;8BfAf@f?f>f=g00U<S1t!#5c,<!s21!s%+3!s>45O1S1uO1!s$3S1v!s,%w!s,%x!s?,yf<OSO3!#4:$!s+Af0!~>&6f5f7Q1KfWfUf4!~>$Q!~9%VQ!}|&Q1Q!zD$SQ1T!zv$Y!|%+5O2S1zO3!|a1Q!|\37!|\-4O2S1{!sN,!|L1!sP$_!sP+O3Q1`!|&%Q1{O2Q!|867!|8%!|,0!u<,W!u<F6O2!u9D8O1Q1z!u,;8!u,-5!u,2z!u,98!u,4Q1dQ!~$~!~$+\f8f:fROCQ1ff;O1Q1gf9Q1hQ!}l%\!}l0Q!}g'Q1kf>O1Q!}]':f>O3Q!}X';f?f_f<O5Q!}S$Q1of<faf`f_f^!|Q$!|A7?f>f@f=fbQ1rf>OHQ1s!sZ+!}3\Q1yf@!{mM!y=&Y!y=F9O2S1|!y@D;!{S-8O2S1}!yL;;!yL-8!yL2}!yL9;!yL6!u&?:!{AF<O1Q1|!ts;<!ts-9!ts2|!ts9<!ts2!{?~!{?0`f<f>fV!{?%?!{?%=!{?,`!{?=B!{?->fB!{?-?fCfcf@!{?/@fefdfcfb!ze$!zU7CfBfDfAffQ1rfB!{?%!sZ'!{G\Q1yfD!{?O!y'<<O2S1~!y-D!v`$~!y-;?!y--<!y-2~!y-9?!y-4!tC5@!|L-=O2S20!tO;@!tO-=!tO120!tO9@!tO0!zU~!zU0df@fBfZ!zU%C!zU%A!zU,d!zU=F!zU-BfF!zU-CfGfgfD!zU/Dfifhfgff!y{$!yk7GfFfHfEfjQ1rfF!zU%!sZ'!z]\Q1yfH!zUO!x_2B!x_-?!x5%!x\7C!x\-@!z,2Z!s=,!xe8C!xe2!t-7D!t--A!t-9A!t-;D!t--!yk~!yk0hfDfFf^!yk%G!yk%E!yk,h!yk=J!yk-FfJ!yk-GfKfkfH!yk/Hfmflfkfj!y9$!y%7KfJfLfIfnQ1rfJ!yk%!sZ'!ys\Q1yfL!ykR!x>1F!x>-C!x>9D!x>;G!x>~!x>;kfGfIfaOC!#QI$UZS21!tG~!tG%fHfJflQ1JOB!#A>%bQ1NQ1:fl!vQ%ffK!yq%I!yq,l!yq=N!yq-JfN!yq-KfOfofL!yq/Lfqfpfofn!y?$!y/7OfNfPfMfrQ1rfN!yq%!sZ'!yy\Q1yfP!yqEf0Q!wG~!wG+JfLfn!wG/e!wG&o!wG'!vr$gfL!wG,o!wG=Q!wG-MfQ!wG-NfRfrfOO5p,5Hlawsg00Vo!uW4!#\~35!|^$p,6clientO8!z^%XG!sa83envO5S22!sL%Yb!sL@3!sL%[9!tR@O5S24!sP%\V!ss:4S25!sI%]n!uJKO7S26!s[%_K!s[CO6S2!#^:%`c!uK@!v?&b:!sL<!tO+6S29!sT%cY!sQ&!sK$!sE&3S2:!sE%e7!sE9;!sE%fV!sE9<!sE%h4!sE9=!sE%iS!vMB!xi'6S2>g00k1!uPD!sZ,7S2?O2S2@O2S2AO2S2BO2S2CO2S2DO2S2EO2S2FO2S2GO2S2HO2S2IO2S2JO2S2K!#35+Qfvfuftfs!~]$!~M7TfSfUfRfwQ1rfS!#35$!sZ'r!#3?ZQ1yfUOSO3f0Q22Q2KQ1LQ23Q2J!ti,Ufzfyfxfw!t7$!t#7XfWfYfVf{Q1rfW!ti%!sZ'!tq\Q1yfY!ti'!t`%LQ24Q2I!ti,Yf~f}f|f{!t7$!t#7\f[f]fZp+01@Q1rf[!tl%!s]'!tt\Q1yf]!tl'!tc%LQ25Q2H!tl,]p+01Cp+01Bp+01A!tS$!tC$!t37`f_faf^p+01DQ1rf_!tx$!si8!u4\Q1yfa!u+'!t{%LQ26Q2G!u+,ap+01Gp+01Fp+01E!t_$!tF'!t67dfcfefbp+01HQ1rfc!u/+!sl7!uCeQ1yfe!u;'!u2%LQ27Q2F!u;,ep+01Kp+01Jp+01I!tk$!tR,!t98hfgfiffp+01LQ1rfg!u>+!so7!uRqQ1yfi!uJ'!uA%LQ28Q2E!uJ,ip+01Op+01Np+01M!tw$!t^,!t98lfkfmfjp+01PQ1rfk!uJ+!so7!u^}Q1yfm!uV'!uM%LQ29Q2D!uV,mp+01Sp+01Rp+01Qp+01Pp!tj0!tB=pfofqfnp+01TQ1rfo!u_+!sx7!us~!us-Q1yfq!uk'!ub%LQ2:Q2C!uk,qp+01Wp+01Vp+01Up+01Tp!tv0!tNItfsfufrp+01XQ1rfs!uw+!t+7!v3~!v3:Q1yfu!v''!uz%LQ2;Q2B!v',up+01[p+01Zp+01Yp+01Xp!u&0!tZQ!tI$yfvp+01\Q1rfw!v4+!t57!vH~!vHFQ1yfy!v@'!v7%LQ2<Q2A!v@,yp+01_p+01^p+01]p+01\p!u60!tfQ!tI$}fzp+01`Q1rf{!v@+!t57!vT~!vTRQ1yf}!vL'!vC%LQ2=Q2@!vL,}p+01cp+01bp+01ap+01`p!uB0!trU!tO%p+01Bf~p+01dQ1!},$@!vX+!tA7!vl~!vlUQ1!y_$B!v^'!vU%LQ2>Q2?!v^+p!w:'gp+01fp+01ep+01dp!uK0!t{U!tX,!tg$!xK$h!vd&D!vd+!tD7!vx~!vxU!vd&F!vd'>Q2?!#Au$!w@,IQ!sb%ip!uH'!ui$AO8g00lQS2LQ!uU%IO2ff!#R-&!sN+!tA$j!st$O!#Oi%mcS2M!s[&!t%$H!#S?$p+01kO2S2NO4Q1LQ1gQ1hg00o3S2O!s|+GO2g010GS2PO2!sd$!#ai%gg011^S2!u~$Hg012;S2RO2Q2N!sH'Q2QQ2NQ1tQ17O1S2S!sr$3QS2TO2Q1MQ10g014iS2UQ2NQ!sF&5IS2VO3!#b|&!yr-!vD$mp+01l!u3$!ub+!xc,!x;U!wp,!x#$!wu$n!yr&J!yr+!tD7!wi$hp!z8~!z8N!yr&L!yr'!x`'!zQ$J!x`,mO2!x]-Q!xX-JO2Q!xS'K!x1-!s6$Q!xI$!sl+nO2S2W!xV0W!x-$Q!xI,Q2U!s<,!x?-!tI6K!tI-L!tI2L!tI2oO2S2X!tI0X!tI8X!tI1!y`0Lp+021p+020!sz$!uJ$p!xG0!wwU!wT,!wc$Mp+022!y`&N!y`'!tD8!yt~!ytU!y`&P!y`&!ws4M!ws-N!ws2O!ws122O2S2Y!ws0Y!ws8Y!ws3!s{-P!s{23O2S2Z!s{0Z!s{8Z!s{/!xn0Pp+025p+024!sx$!tz$p!wU0!w,U!vb,!vF$Qp+026!xn&R!xn+!tD6!y&~!y&V!xn&T!xn,!wM%R!wM25!wo0!s>,6O2S2[!wW8[!wW1!sa47O2S2\!sa8\!sa,!x80Tp+029p+028!sh$!tP$!vw0!vOV!v+,!v;$Up+02:!x8&V!x8+!tD7!xL~!xLU!x8&X!x8/!w3,9O2!w07!sF+:!sF+VO3g015g!s?&;!x&,V!sU,;O2S2]O2g016ZS2^Q2]g0176Q1:!#kW$f>!#:4+\!tn&!sc'<!#:4,2!w?$!~>,!sK+=!t'$7_S2_Q!$>D%!$K6$2`!s6$9O1S2aO2S2bO2Q10!sf%!v2$f0O2Q2^f0!st,>!#:-'g018<S2c!uz$Dg018US2d!tx&_g019RS2ef1O1O3Q1HQ1CO1S2f!$GU$1:_S2gQ1C!s%$!sg&;9S2h!sg&`Q2ef2O1!vb$<GS2iQ1Cf0O2S2jO3i211bpB012!vB$!#p{$i221apB112!#:V2Zp+02?!u5$!v0$!vZ$p!zE/!yuV!yR,!ya$[p+02@!{T&\!{T+!tD7;p+02!yc%p!{r~!{rI!{T&^!{T-!y`$\!y`5@O2Q!y;4^!y;6AO2S2k!#5?&!y9'Q!y4+bQ!y/+!y#%Q!xz1Q!xu+c!xu+Q2j!$32%!xa-!x\,!{j%k!tn5_!tn6B!#B3+!tk5c!tkLd!tkG!zG0^p+02C!tQ$!vF$!vt$p!y-0!x^U!x;,!xJ$_p+02D!zG&`!zG+!tD7!z[~!z[U!zG&b!#Aw,!wv'C!z77b!xG6E!xG?f!xGLg!xGGg01<i!#Ce$,2AFp!wP'!sh$CO5!#=?'g01>CQ2PO2!#D>-aO2S2lO2!sJ$lQ2TO2O2g01?YS2m!$,=3!v8%2O2S2n!$,C5!tF$O1O2S2oQ1cO2S2p!t%$g01@@S2qQ2nO1S2rQ2QQ2qQ2oO1S2sQ2qQ1cO1S2tO2S2uO2S2vg01@`S2wQ1]!w6$`!sL$gg01AES2xQ2nQ2rg01AgS2yQ10Q2rO2Q2pQ2ug01BAS2z!sa$]!sg'0!#Qg$BgS2{!tK$!s%%Qg01CGS2|Q2oQ2sQ!ss&sO2Q1cQ2t!s7'!ti$}OBO<p+01MO4S2~Q2vQ!vD$p,5lv_ofg01CjS30O1!s8'!$$`%!v}$q!s;+30O1O1S31!s;/!sP$1S32O2S33Q!uq4Q2x!sg0Q31!tk&31O2!sm0Q32!sA'!st$4O<p,5Hlv_wO4S35Q33!u/4ECS36!u/D!$`w$37!t#&8!tuB6O1Q37!tZ'7!tu6!tj-rO4S39Q38!tj+fk!uc'!s3+!te2!sH,O1S3:!s;/!vn';O2S3<!tw;!sg,Q3:!tw':!tw$!sm,Q3;!sA'!st$=!u&%fk!vn%>Q3<!u&36!u&D!vi&?!sz&@!tpB!vi$?!tU'?!tp6!te-!vi$AQ3@g01F\S3B!vI4C!#<R$!ub$S3DQ!sI$!zG1E!sI'!xY$FQ!sl-!sI'G!sI'!u9$HQ3B!~$%3I!s?&!|F$3J!t,/!uo'K!sb'7O2S3L!sb$!#3V4oO1O2S3MO1S3N!s{'qQ3M!s>%O!td/!t$'P!t$'?O2S3Q!tK0!uu&R!sI'!sl$S!tK+!#5@-oO!uo$TO1S3U!tI-T!tI%Vg01GAS3WQ2`Q2aO2S3XQ2^!sL$`O2S3Y!sZ'aO2!s?'b!#7d&S3Z!s/'[!sN'!s\$\g01GiS3]g01HES3^!t,%f1O3pB0000i232HapB0123S3_Q3\Q3]!si'b!#8l/3S3`f1Q2yg01Hig01IO!t7'O2Q3YeS3aO1S3bQ3Zp-0!#5~-J0S3cg01JPS3dg01K<S3eg01KhS3f!sI%LQS3g!s1%M:S3hQ3hg01MYS3i!w'%jO2S3kQ!sV$Q!sQ$Q3hQ!sD$2S3l!s9'iO2O3S3mO3g01N8S3nO2g01NdS3oQ3dO1O3S3pg01ODS3q!s8$g01OdS3r!sf$r!tR%PBS3sQ10O1f3!s;,`S3tQ10f3O2S3uf3Q!sJ&O4S3vO4f1Q!sl-Q!sR%!xe$w!sR/!s2/O4g01Q>S3x!s7$g01Q\S3yg01R@S3z!s;'RkS3{g01SJS3|Q3|g01SjS3}g01TJS3~Q!sQ&Q3{Q!sG$Q!sB%nS40!sB:URS41!uN%V=S42!s1&`S43!w~$t!$ss1!s%:!$e?1!$e]1!#NT$44O1S45O1S4!|c$!s$ES47O2S48g01WCS49!t`$3Q1=O1S4:O2S4;!xO$WfS4<Q!sF&uO2S4=!vp$XMS4>O7g01XmS4?!uy7f5O6O7Q1HQ3|O1Q3y!sK7Q!v]9Q!vX'YQS4@Q10Q4=Q4;O3Q!t\,4O2S4AO4Q4>!t5-!sv?Q48!sf$!s['O8O8g01Z4!sY,}O2S4Bg01ZVf0f2!}C%[HS4Cg01[hS4DO2S4EQ1MQ!s9$\Hf!z@$Q4DO!}0$]4Q10Q2Vf1O3O4S4Fi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127i284__x2!s4$8i294__x!#E2$9i2:4__p!sP%:!~o/!#[5+47f2O2f1O2f3!#:r$1hf!s2$S4Gf!#;,%!sK%!$Dw1127!s+$8!s+$9!s+$:!#OR%!#Eg'2!wJ$H!#W}$2PQ4Hp+025fBfVO6i2;7__arith!uQ$;i2<7__sat18!s7$<i2=!s7&7!s7$=!s='>5cstr!s;%>i2?!s5$6!s5$?i2@!s5$5!s5$@i2A!s5$4!s5$Ai2B!s5$3!s5$Bi2C!s5$2!s5$Ci2D!s5$1!s5$Di2E!s5$0!s5$Ei2F4cstr!s4$Fi2G6Hfk_!sD&Gi2H!s6$w!s6%Hi2I6Hlv!sF'Ii2J!s6$!sF&Ji2K4Hbd!s4%Ki2L2R!s2%!wb$47!#Hl%g01]S!#[s/F!s;$^mS4I!#r'$4JO2S4KQ!#FA$!#D>$!#BX$!#@Z$3AQ3@Q3CQ3DQ3EQ3FQ3GQ3HQ3IQ3JQ3KQ3LQ3NQ3OQ3PQ3QQ3RQ3SQ3UQ3VQ3XQ3[Q3_Q3`Q!#9O13cQ3dQ3e!#8`3jO1S4LO2S4MQ3mO3Q3nO2Q!#8L'Q!#8D%!#7Q0!s+%wf2!#7M,!s2/1!#89,4NQ!#7U%!#3<V!~D'!#3+$6O2S4O!~O&S4P!#4>B!#898Q!#5994O6S4Q!t]BAg01_KS4Rg01`2S4S!s<$3Q10!#?'$4TQ1:O3S4U!tu+V!#67`Q42!s+$OQ!#9bJ9O1S4WO1S4X!#8{6YO2S4Z!#6}%!#6=&S4[!ts,~!tsV!uy%VO2S4\!t$$!u+%A!s@&!{^%]O3S4^!tA+_!szB^Q4RQ!vh+!#82$O8Q4BQ4F!}5$!#3/$!#3D$6!#6d$!#6\$!#6F3gQ47f1O2S4`Q1Lf3Q2^f1Q2b!#V+$gQ2Qf3Q!v9%af2O2S4b!#f'+!sC%!u8$c!#E#$4c!sb&!$Tg7!#6n0!#6h&!#fs,XO2S4dO2p+025Q4dfBfLfRO!#5l$;!s+$<!s+$=!s2->!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$!vA%G!s+$H!s+$I!s+$J!s+$KO!#i3&!td$!$UF$Q4K!v/$4!%,k&1`US4eQ1e!$Vz{p!#[U%2IQ1JO@Q1I!te$pQ1JQ2iQ1If0O2O3S4f!t_%ah!tY3f1O4S4gQ1L!#Ia$p+0!uT$2^!#q8$2Kg01c?S4hO2Q2_Q!#im%<!s%14!|1/iO1S4jO2S4k!#\?$!#h/&M1g!xB$M!#`d/d!u6$p+02Hp+02Gp+02Fp!#_U/!#_,T!#^b+h!#\D&2J!#`d%f!#`d'!tD7Ep+02Dp!#a&~!#a&L!#`d%hOSO3p+01JQ!yf~!yf&ip+02K!yf+!yQ$Q!y82N!y8/NQ!y3$!x\1!xW%g01dYS4l!#55$!|>$MQ1!vO$D!$^c%0O2S4m!#v_1!tR$Np+02Mp+02L!ta$p!wn0!wFT!v{-!w2$jf1!y#&!$JN'!tA8Jp!y@~!y@S!y#&mOSO3i2N3Ha!w0%Ni2O4filepB012O!w,,C!#4J%!#9S$nO3Q4lQ1;Q4nQ1;!w:~!w::!xt$!w;[f0p!w8~!w8HP2a0!w%$Pg01e7S4oQ!#3m$lO1p!$,~$g01fMS4p!s?,O1Q4o!$_D%!v21!$;~$!us%K!v?$O7S4qp+01eO2Q4pQ4q!sd$!$g8&p!~y'nO3S4!vg$L!sO&rO1g01g]Q3cQ1UQ!%Aq&!#Gx/OO2S4sQ4JO2Q4sO4Q3oQ1UO1S4tO3S4u!um$!u9$i4S4vQ!s8&!s=%3g01jF!#lS$20!sL$k]S4w!s8'!s=%3g01lo!s:&1!va&!tN'QO2S4xQ3h!s%H4L!#9M-y!#Bk4zfSg01nES4{!#o=%nQ1hQ4xQ2qQ4zO1S4|O2S4}O2!sF3SO2S4~O2Q2w!#@t+10f0i2Q1x!xQ$Q!s9%!#T,$o0Q1gf1f0O2O1i2R1y!sJ$R!sP%S5!yH$n!t1%2yQ1!s6%O2Q4}Q4~Q2zQ10!s%4h!t@$!t;'!s19h!x5'y!tW&NS51!te'201S52Q1h!th&4O2i2S1m!sc$Si2T1!%Fh$TQ4x!um$yQ10Q4xO2Q4|Q2Sg020US53!#n'-!#mx%!t]:]!#mo&qf0O1O2!uv'4Q4zQ2S!sD'SO2S55O<S56OBO!#h4%!#c14mO2O2S57!#qK82!t0$S58!#qK$59!#h[&Q57O1S5:!#qF%58O1S5;!#f3$5<O2S5=!#hd7Q57Q5!#jL&5:O2Q59Q5<Q!#q&6Q!#p}0Q2|Q58Q5!#jo&5;!#px+!#pm'XO4Q5=!#QOZ!#gn62:!uy%>O1!#Gu&qQ5>O1O2!#Qz0!#g-42:!v{%?!sa0!%16$!#RK3!uj&!#Qq%!#Qo2w!#QK/5@!#QK`!#LJ'Z!#]\/!$0$%2S5!#Mm'5B!#]dIA!sn$@!w_$!#MK&!zB%CO3!#]z'!#LjF!xn'gQ2Qf0Q4Y!#[{$S5D!~^$Q1hf!$3h$!#@w/!#Kx%!#|;-!zp$Ep+02@f]O!#Y|$!#Kc~!#Kc-!%I:%!$4h&!#7,&4}O4Q2gQ3q!$2m$5FQ5Fg021:S5G!sQ&2!$zB'p+02RO2Q4|O2S5HQ3cg022NS5Ig023aS5JQ4zf0!#X?$5IO1O3S5KO4i2U4junk!vn$U!$#7'!tZ'2p+01oQ5H!tZ%!tR$Q!tM+3!tM0S!tM&Q5KO4!sv'!#@C/op+02!{T$S!t~$p+0!#Ek$!#?6+!#>iT!#>F+3p+020!#@C'21OHg0254S5Lg026DS5!t6$!tO7Pp+02Op!#@n0Q4np!#E%~!#E%-O!tK$5!#D-%1yO2S5!tY$4Q1HQ1;O1S5!sI$3g027TS5PQ1eO1O7!$NJ/!#AU$1!w]0T!w]&!x086!sQ0V!x08!s\57!s\0W!s\5!xd/!w]%X!sP$!t3$p+02Up!w@0!vrU!#D@+!v^$4!xd,5OHQ5LQ!xZ%!tE7!xn8!xZ&!#Jq~!#Jq'!xZ%9Q!xO%8Q!xG%7Q!xB1!w7/9!w70Y!w7/!#=C926!#9F$Q!#=C99!#7c$R!#=C%S!#=C+QO1S5T!#=C&RO1S5U!#=C%VO2S5W!#=C9QQ5T!#<]&TO2Q5SQ5V!#=CKRQ5U!sd'U!#=C5aO4Q5W!#=CoC!uy%X!#<`/X!#=CGC!v{%Y!sa0Y!#=C<!#=@3tQ10!#:H$Z!#=5'!#aWAg028nS5[!#<$%4AQ!#;u,!#;s@!w=$!$HL$Qf!#c#%5\Q1hf!#<g$O3!#;^$!#;X-lO2S5]O!#n1$!#;Q~!#;Q,!ts+!tU,ZO2S5^!#Lr$1hQ5^!u#&Q!#WM$!{}/[O2S5_!$Jo$10!|K,<f0Q3cQ5IQ!#;K$3!#;K-O4i2V1z!vF$Vf1Q2QQ5_!v@&`f0O6!sn,;Q5`!so02!so1!ta6\O2S5a!ta+!#7M'!~p$:f0!#6-%Vf7!tG$a!tG&bf1O6!sT,<!~a%5bO4g029U!sk'!vG0]O2!sd&c!tc'Q4zf4!s3+3cQ1]Q4y!s/-oQ1]!u2$3S5df!$7O$]Q4zO2O:!un,=Q5cg02;1S5eQ5I!sw+!s4$g02;NQ5df4!v'0!v,';g02<dS5fp+02^g02>=S5gQ12Q45O1S5hg02>eS5iQ5h!#l]3<Q1<Q4!$'m$5j!#PW'5kO1S5lg02?HS5mQ5hQ5lO2O3S5n!#@O$;!#YH$f0!#YE&!vF-_O2S5o!vI&pO2S5q!$@D&!uv$;!sZ6^!vz&O2S5r!#gs%;Q5rQ5rO3eg02@;S5sg02@cS5t!ua'AOS5u!uN$:Q5nO3S5vO3S5wg02B:S5x!sN$!u4$nO3O6!s|'wQ5rQ1;eO3g02CUS5y!#<9+;p+02`!u=$!sd$!xg$p+02Yp!#;3&!#@S2p!#:eC!#:B+?p+02<!#<9+=OHS5z!#<9%!tE7\p+02[p+02Zp!tT+!#<9%!#<_Ap!tzX!#<a2!#<9$A!#<9%@!#<9%?!#<9&Q5iQ1@!#iz,!$,c7!#s`7!s>-5k!#Wm,5{!#X$35|!s95}Q5mQ1@Q5}!zX%~g02E0S60Q5t!td$>Q2`!sJ$>Q1tQ!si$2O3!sA7{!sA'nO4S61!uD$5O1S62Q5Lg02E\S63Q1;Q!s+@g02FI!#Dw$64Q2i!#bP%BO2Q64O!s8-RO2S65!s;2ZO2S66!sv'!s?-J!sf&S67!sV/^O2S68!tT1!sE-N!tD4VO2!sN6F!sN&O4S69!sU/`O2S6:!ub7!sK-P!tj+;!s;,X!t78H!sQ+<!t5/\O2S6=!t/<L!u=4T!t+8D!u=->O4O4Q5O!wt=!s_-Q!t/4Y!t/8I!t/+!s:,]O2S6?!t%<M!t%4U!t%8E!t%+O4S6@!s?%Q5q!sS,!t/:O!vq+A!s[&4nO2S6B!sR6G!sR+C!t`/[O2S6D!t0<K!s\+E!s;,SO2S6F!sT6C!sT+GO!uF+Hp+02A!#N4&t!~[-!%wL'O2S6Ip!#3d6O!$JR$BQ1AO1S6!#wk$AQ5~O2S6!#yk%6Jg02G6S6LQ1eQ5!{_$KO3dQ2yQ4Cg02H8S6MO2S6N!$6[&2HXS6OQ5~O1Q6M!sR&1BQ1Rg02IXS6PQ10O2S6QO1S6RQ2iQ6QQ1VQ!s?$Q61Q62O4O2S6S!tR&Rg02JDS6T!s{&SO3dg02K5S6UQ!&09%2LMS6Vg02MUS6WQ5L!z_=!s+%GQ6F!yX%6DQ6E!w~/_O2S6X!sO'A!s?,WO2Q6C!zf1aO2S6YQ6@O4S6Z!|$B!#4G&66Q67O4Q68Q69O4S6[!sw%f!v7$\!s]1;Q6BQ!~7$6=Q6>O4S6]O4O4p+02BQ!xK%A!xK&@!#ND,2i2W1tpB012WQ5sQ!#=q$_Q5vO3Q5qf0O5Q!#=4$5zQ!ya'!yB:!#:$9!#9w4<!s+'!#:L-!$JQ$6^!#9^2!s$3S6_!#9n%6_O2O3S6`g02N\g02OHS6a!#9U5!s{$!#9p+1tQ14O1!sF,!#`u$O3S6bQ!#C,+6O1S6cQ!#B\$6c!sG%dO4S6eQ62!yT$!|i:!uJ+!&%D$6f!u2,gO2S6h!v]'g02P4S6i!ve%2eQ2QQ5pQ2qQ4yO1S6jO2S6kO1g02Q8S6lp+02`O1O3S6m!x3,S6nQ2yQ!}S+6`O2S6o!}S'Q!}N%6IO2Q6oO3dQ!}>'Q6OQ6`!}9/!|y6e!|y+p!|y'Q6T!s^&p!|t%RF!y8$!t_%!uC$g02SfS6qQ1:Q5qQ!#DS'6dO3S6rO3S6sQ4yg02TKQ4y!#E^+!u2$tO2Q6mQ1EQ6V!~r%UHS6uQ1EO2S6v!tl$uQ1Eg02V1S6w!{l'!|i/!|<&!#Fi+6t!#G8$6xO2O2Q!|-0!tv$6I!sS&62O2S6yO3!|D'O5f0O4!#mr&Q6VQ6WQ6nO2S6zg02VZ!#Je%?Q5p!#MU,yg02X:S6{Q1CQ4yf6O3O2!sF/Q!sA'g02XYS6|!sO-3O2S6}!#K6-S6~!sZ$}Q6s!vI$!#L=%B!#Kr$2iQ5IQ6}!uT$!#LU%yO2S70g02Y7S71Q6s!yx$oQ4I!{F%72O2S73Q6kg02ZTS74!vZ$s!vT,5p!{b$S75O2S76!s?&73O2Q!sS5!x4$!#<#%!%hw$76g02[2S77!xu$h!xo$g02\NS78!t''O6g02]nS7!#k>$!wz&O1S7:Q75!u%&2QQ4J!tZ&;O2S7<g02^KS7=Q10Q7<Q75g02^gS7>!uX$!sR$3O4O6!t,$_JS7?Q5oQ72Q4!wB$!#Z$$!ux%@O5O5O<g02``S7AQ6zO1O;g02b7S7BQ3q!w%%6~O2!s3+55g02cJS7C!sF,xf0Q2qg02d[S7Df!$X2$7EQ2SO5g02f2!y?&A!#N:/a!#R6&7Ff1f3!sQ$gLS7G!$9j+7F!#]T%QQ7F!#^X$!$9h$O1f0!$:9-!s|,b!s|+H!sb,H!sb/S7IeQ7Ig02h\!tg&C!#44%2QQ5E!se&JQ6jO2O1S7Kg02j<S7Lp+02dO1fig02kOS7Mg02kk!sj+7Jf3Q4y!{K2Q!{F+:!{F&7Ng02mHS7OQ!sz+O1f5!{=57N!{=-7OQ7NO1O2O:O7Q2!#55$i!tI&Kg02nZS7P!sy/O3O2g02om!tq&D!vH0d!vH+Qf4!u-?;!u-'R!t'&eO1f6!t|6R!{c%0Q7MO;!#Ve$!tp&D!w#&7Q!vt&Q!tx+e!tx%Q7Qg031GS7S!t\%!sD,3O4Q!zM-7Sf5!sG,f!u]%!z^-Q!zY-!uf/f!uf&f0Q!zZ&Q7Mg032\!sM0g!sM&Q2S!|Z$S7TeQ7TQ4{!z+,!sV/h!ve+U!uR$S7VO2S7W!sT,7U!}w&X!$$v5!#}g&gQ50!sV$V!}Y&2!sm$YQ7VQ7X!$$G82Q!$$GD!s4$Q!$$G&Q!$$B&Q52Q2Q!$$=+!sT$S!s+$TS7ZQ7UQ7!#f5&7UO2S7[Q6jQ6cQ!$$4M5!x7$6c!sn&6cO2O<S7\!$#q'!~F+!t0$]!}e'U!#uC$7^!}h$S7_!#tj$!sG/!%,3$!~-&`g033lS7aQ7]Q7_!sO0!v%/SO1S7!sx$!$F8$g034US7d!s]$]Q2yp-0Q7]O2Q1M!s1%Q7]O3eO3!w}A7^Q7c!wi`!w8+7[Q4|Q7bQ56OBQ2b!s%$!x~%!u/$e!#dx&bQ2bO3eS7fO<O6f5O4Q7`!#mI:E!vF%g!#mI9HO1O2S7h!#mI$7i!#mI'7gO1S7j!{Y$qQ7hO1S7k!#mI$7lO2S7m!#mI87gQ7j!yT'jO2Q7iQ7l!#mIJ7hQ7k!sd'k!#mI420O4Q7m!#mIoR!uy%n!#lf-7nO1S7o!#mLERO2S7pO2S7q!sg0qO1S7r!#mR6!$NT%!#mU2!#mK,!$T}Q_!$U$:3O6S7s!$b/K!$Qn-^!$'I%!#4l$tO3S7u!$'LN!$Q2'!~F'5\!$'M$!#6H-f1!#6m$!t3%v!$'V5!$PJ&!#6v/3;O2S7w!#7Q&O2S7x!%%U$7wfB!$'o~!$'o4i2X3HB!$^K$XO4Q7WQ4l!#kQ%1]!u2,!#9,-jO2S7y!#90%z!#90%{!$76'!$pY%!$8B${!si9i!#9p'|!sf&}!s-&~!#34$8!vV-7|!w$%81!s-&!%+{%!#5/@~Q82!#5/c}Q81!skd|Q7|!~r'|O2S83!#:-%7\OB!s1/!#62$7e!#9Y%!#9V$}!z2+81O2S84!#<vF7YQ7}!vZ&!sI-6cO1S85O2!uJi!u?%85!u4$O<f0O4Q84!#;e0zO2S86!x;&7z!#;e$87!xT&8!#;e$!sG/!#;e-89Q7aQ86Q88!sJ07!sc$:!|C&d!sH$6!#;K%86!#;K'!s=$!#;KE87Q8:!v1dz!u4$!xU%z!$@m$!#;S0!#;6%7O4Q89!#;6:G!uo%;!#;69JO!xs$<!#;6$8=!#;6'8;O1S8>!|A$qQ8<O1S8?!#;6$8@O2S8A!#;688;Q8>!u,&8>O2Q8=Q8@!#;6J8<Q8!%&8&8?!#;652O4Q8A!#;6o!%#'$8B!#:M-8B!$%YGT!v{%C!sa0C!$%Y8!#;,r7sQ!$gq/!$@0E7uQ7t!$@0%U!#:\Xf1!%;h$!$dX-Q7vQ6c!#7O'!#:Q9!$cu+3=O2S8DO2Q8Dfq!#:>~!#:>4!s+$Xi2Y4dHa!#:E$YO4Q80e!xL$CQ!#_J$jO1O2g035;!s4'!#34'}!{R$!sR$!#Nw'!#}N$2!#:L'S8EeQ8EQ!#WA$2QQ7yQ!#We%j!#P#${Q7>Q7y!s9&3O4Q7G!#FN%7{!sX&72O2O3O1Q1H!$R1$8FQ1B!s1$g036P!|B$QQ5]!#>t%jO2S8G!tm6m!tm'S8HQ5]g037jQ2iQ!#XL%!s1&2VO2!t9$0!tA&0O1Q8FO5S8If3f2g039;S8J!tu&8G!tK&7!{j$!&St&!$-[&8GQ8HO2S8L!sM&2VO2O3S8MQ1LQ3]!s+&3]O2S8NO2S8OO2f1Q8JQ8MQ8OQ74!sp,!yt%QQ8K!#=H%P!s{'QQ7!#\Y&S8QQ!#\/%!#6i%f!#C6$!{%$W!t`$Kf1O6!w]&8QQ8PQ7>!u:%!#[s'Q8JQ3]Q8NQ7M!s2&3]Q7MQ7M!#pa&g039VQ5]!sy$LQ8IO4eO7g03:f!un%!sB$I!$9n%!#@>6mO2S8R!#@A$8S!x%&T!x%6n!x%,UO2S8!%2w$!s{,8S!v;%8U!z9+W!#:;AV!sa,85O2S8X!sK/8!z#$Y!#=id8TQ8X!skdSQ8!$T0&8S!{K$!#>^&Q8UQ8Y!sB'YO!$n}&!s=$O3e!#;m/f3O4Q8W!#A=+!wV2nO2S8Z!wV&[!wV&\!#Hl-8[!y}+]!#AhI8\!s_&!#AXf8[Q8[!ud'[!v$0O<f5O4Q8]!#A`/!uU/o!#GE&8^O2S8_!yV&8^!#Au%`!yQ&a!#Au%!sG-!#Au/bQ7aQ8_Q8a!sJ0!#Au$c!#Au+_Q8_!#Au&_!#Au+_Q8_!#AuF`Q8!#VBc8^!u4$!vN%^!#Au=<O4Q8b!#Au:L!uo%d!#Au9O!#>z$e!#Au%f!#Au+dO1S8!}\%qQ8eO1S8h!#Au%iO2S8j!#Au9dQ8g!u,'gO2Q8fQ8i!#AuKeQ8h!sd'h!#Au57O4Q8j!#AuTB!#4F13:!#4F$S8k!#A2/k!#A2$!#BL=Z!s]%l!s]0lO1S8m!#BOEZ!wU%!#WB/8n!#BOYg03<:S8o!#V[O!%$/B<Q!%$_'!$[{G^Q5CO3S8p!%9t07Q7s!$F0B!s+$!#By%g03<^S8q!~^&5\Q5!#4m&QQ5!%k|$S8rf0O!%8B%!#C$0g03=8S8s!#C&+CO2S8tO!%5s$!#B{5i2Z5cstr!%7U$Z!s+$!#C2w!s+$Yi2[4dHl!#C8$[Q!u_+8S!#8f$!#4:%S!#4^$8!#kE$8sO2S8ueQ8ueg03=U!$m_28SQ8RO4Q4tO3S8v!sf&3eg03>hQ!s7,S8weQ8wg03@7!sj4[Q8Z!sj+xp!$=D&NQ8\!#=^+oO1O1S8yQ8ZQ8If1fNg03AOQ8xQ8[!#j~$Q6cf0Q4EO7O:Q4vQ!sr&!#mM%NQ2eQ8\O1Q8yO3O3g03B!%\w%!$>a$O!#mn%8^!#qd&8z!}f,!#t7$8{fNO6Q!$oG'O!t'&OQ8zQ8{!s~&D<!sE&Pp+02M!#9@-30O2S8|!#9C%}!t>$!#Y`%8~!t<,!$$z$90Q8|Q8If3fCO:!$Hy$!t?&P!uD$~O1Q90!#|T$MQ8}O4!sE&Q!#t3+!tH+1!#nK&!#pD132!#pD%1Eg03ERp+02R!$L<$!$s:932O2S9!#_R$S92Q91!x,'93fUf3f2Q8J!yy$!yk$1hQ1O!$5N03Q4:O!$,g+94O2S95Q62O2Q9!#M-%91Q95O!t9$6Q3]!#9W:N!sI%!$mF:QO1O2S9!$mF%9!$mF+97O1S9!$mF&98O1S9!$mF%9<O2S9!$mF997Q9!$mF&9:O2Q99Q9!$mFK98Q9!$mF&9!$mF529O4Q9!$mFp[!uy%!$mF/9!$mFH[!v{%!$mF/9?!#8}?10Q3p!#8{'!%?TE!%>tC!%;P,!#9b9!#8vF!$Wv$!%=H4!$6#7!$I>9!%OgK9@O2!t;&9!'3v$!#it%2!s3%!#;'/Q!%<7$!%<5V4`!|r%f2!$nU'!}-09@!tN$S9A!|j%!sP%!}m$BO2f4!%K`A:!%le03DO2S9CQ9A!%;p$aQ9Cfnf~O!tx%!$Z^~!$Z^-96eQ7MO4g03G4Q93Q!#3@$3eO7Q1ff!#@#$HN!{'%!%lx%!#81$Sf!#}]/33!#}]&T!#3d:O!{g%DQ1bQ7n!#3K%E!#3K+DO1S9FQ2QQ7o!#3C%GO2S9H!#3C9DQ9F!~]'FO2Q9EQ9G!#t{Kn!t4$!#cX$o!#3C5:O4Q9H!#3Co\!#3C$I!~`0I!#3CG\!vZ%J!sa0JO!$yc>!#3F3!%LO/!%]i%2!%]8/4O2f4!%]%-f1Q3uO4!$z/f;!$z/2!%?~%2S9KO!%Xj1!t5X!$e;'AO3S9L!t8$;O!%YlN!s[&!t~$9KQ4]!$z{,!#3ZM9i2\4__x!$aa$\!wU04b!~c$hf1f2!#3;$Q1gQ4GQ2Qf4!|N$!%X/G\!%6j$b!}5,EO2S9MQ2P!%XD-a!&<@$@p+01D!%HP~!%HP4Q1;Q2cg03Id!{-/PO2!&~r&!s5'!#3K-4O2S9N!#6T%O!s>%!$/1%1f6!#_x$2c!#VV&!s_-5O2S9P!s_&!s>&f!ys$RO2Q2^Q9RQ9P!|S%SO1S9TQ3]Q9Sf1g03K9!sx66O2S9U!sx&!#gV%f!sf$W!sx&W!%zv%Q8qg03KSQ9WO1!s3%LnQ7pQ!sP$!s6$NC!ul/RO2S9X!sE$g03OZQ!s3&!s$%!#6=%7q!#Bd9U!|C%Y!#6?%Z!yY%7!%{D&9YO1S9[!#6?%\O2S9]!$+<9q!s\$!#5Y$rO2Q9ZQ9\!#B\KYQ9!#[J&9[!#6?5=O4Q9]!#6?o_!uq%^!#5\/^!#6?G_!xj%_!sa0_!#6?B!#6<4w!#5iI!#Ta\!%0n+9`!sVA5AQ4R!%X5,9aO7S9b!%Z/f!$tZ$Q4<Q!#7D5!uQ9!t|I!su+!#6SR!w[,!#VT&f1!}?$!$;3$S9c!#T$&f1Q2S!%go&!sR$9Bf3O2S9dQ2^f3f4!#6dDf0Q2T!~S&DO!&Ex+3HO2fB!#C,~!#C,6O3O1i2]4Hin'!v+$]Q9T!#C?'Q8S9e!#Pq29QQ9P!#PY%Q9RO2e!#n:%!$pI$2f3O:!%F4,2Of1O3g03RL!sp4OQ9N!#QK'f!sE2p+02Q!sG$g03S!%RY'4addrQ1KO3S9gO3S9hp+02Tf!#<J$e!sk6R!t~%9gO3f0O!&4T'L!%DH$2S!x\+Q9UO2O2O1Q9eQ9g!$3~$L!#8e87O2S9i!#7k%jf2!si%2Q9i!si&3]O2f0!t80U!yO$2^f3!sn,8!#7C%!tB'4O2!#:%;:O2S9k!tB&lf5!ss%5Q9k!tB+!#GH:V!#4S$m!#8H9Y!#5U$!#Ga&o!#Ga+mO1S9p!#8P&nO1S9q!#8P%rO2S9s!#Gi9mQ9p!#7j&pO2Q9oQ9r!#8PKnQ9q!sd'q!#8P5AO4Q9s!#8Poc!uy%t!#7m/t!#8PG!#p?$9u!sa0u!#8PC!%ms04M!%m|&kQ3lO3!%mkCw!%~I+v!%~,0!#98Ag03U6S9v!#9Tl=!#9T/Q9aO7O6!#8{f=Q!%k93!s}+!u7:9bO6!#8N_f!#TO$9cO2Q8s!#7m$Q1gQ4a!~o'!#8<&!#B3$!sJ'!#8EBp+02ifG!~,,LO2fCp!&is$!tj$!#Gg~!#Gg-7MO4i2^2_H!uw$^i2_2H!%RY$_!#;:$n20010!s#$12!s/&!#6[4Q9VQ9U!#7g%f1O2!%\s$_!s+$Qg03UZQ9fQ9hO2ef5O6Q4vQ!#7U'!%c^$^p!$~S/Uf3!%Xh$35p+033p+02RfWf0f5fAO<Q!'tH&!s\,!sW7O7!':&'!t+0!t1'!sU$Q4tO7!x>$!sy,!%$1$f4!sy&6p+034!s`$!sy1!%$Y+!#6[$f4!sU$!sy$!%@>/Sp+038p+037!sw+!tw$1p+03!y%$gp+02fp+02!t%$dp+02cp+02bp+02ap!%&M4!%&++W!tQ$Q!%'''U!%@>$!$qdA!$pO'6!$xD1jO2S9w!s;1!#gl$x!s\,!sT+bO!$y_3!#LI$y!t73!sY+f!$vv&9z!s;,nO2S9{!te-8!$y['!t#,8O2S9|!u>9!sp+h!t,+}!s`,0O2S9~!t,-:!u+44O2S:0!s}<dO!${e2lO2S:1!sz-=!u%+!$}gLi!t|':2!tY,1O2S:3!t$-Y!t|45O2S:4!s}<e!s}+5!s;,mO2S:!%':,6?!w&2!$hj%9!$6v$!u/Ag!t0+7Q!$}Y-6X!tz43O2S:!%+&<c!vx4kO2S:9!sz-D!vx-!$nE$YQ!$rw$XQ5Of5!%Fh0!~%,!%Hw$f6!~%&8!}5'2U!~%1!%IL+!s'$Yf!}_$9!~%$g03VmQ1ef8Q9l!$nN7fQ!$ni,!#q^$;O1!$nK/::fEO5!#ru$!so%2Q!s+$qQ7DQ:!$#H%O!%HK;WO2O2S:;Q1bQ8l!#C#$:<!#C#':;O1S:=Q2QQ8m!#Bw$:>O2S:?!#Bw8:;Q:=!#B9%:=O2Q:<Q:>!$&XKl!t4$!$&X$m!#Bw5BO4Q:?!#BwodO!{{$@!#B<-:@O1S:A!#BzEd!v]%!$F5/:B!#Bz<!$EO=!%\xB5[Q8pO!%GkOf0Q8r!%GY53MO2!%GV~!%GV;7wQ7x!%G9'!#z:1<O2S:C!#KF$:D!%Ea0f;!zA$D!sD&E!%Eg,1Q:Cf0!%E\&f:Q:DQ:CO4Q4o!sb+:EQ8DO4S:Ff0O2Q4pQ:F!%pL0!%>d%f<!~0&>!t`$p+02[O7S:Gf5!s^&G!%pF22[f=O3S:Hf;!sI&H!sI&ff>O1f=!s<%!s4%!s@%!te%?p+02^!uy0A!#nJ%O4S:If@!sv&IO1Q!%B:-^p+03Cp+03B!s[$p+03@!t~'3;p+032p!#>D/!s]$np+02mp+02lp+02kp+02jp+02ip!#>I/bp+02_!#>5+`OHS:J!#9k<!s+$:5Q:4!#=r1=O2S:K!#6l+:!#>P$S:L!sL/AO2S:M!#7k2:3!sR&N!sP,9O2S:OQ:!v=$P!sj/CO2S:Q!#9O8:!#>/$S:R!sV,;O2S:S!sJ-9!sJ&TO4S:U!sO,?O2S:V!#9X;o!#:J'W!sZ,7O2S:XQ:7O4S:Y!#=JE:0!sk&Z!sk,!{s$[!sJ-1!sJ&\O4S:]!sO,@O2S:^!sy39~!sU&_Q9|Q9}O4S:`O4S:a!#=#/!z:/B!z:'!#=9;9x!s{&b!#=//!#CZ%S:c!wY/>O2S:d!si4{!sR&eQ9yQ9z!#<h&S:fp+02d!#<k%cQ5Of@!%4@G!%GH@!#}`&4WO1O1S:g!s,%hO!#}SB:i!%4M%:!&SU$:jg03XIg03Y5!%4/+4:O1S:k!%42+!t$$!%GD,V!sA&2a!s<+2!t^$!&O}$:l!$#n0!+6R'S:mQ5mQ:lQ:m!tN%nO4S:o!%4a%!vL'4CQ1;g03YgS:pQ1:Q4nQ4nO3S:q!%4}6<!$$i,vO1S:r!t<'s!tG,tO2S:u!%?O5!%5W,:vO2S:wn!#O+&20000S:x!x&5!%?`$!%5'':jO2S:yO!%5'1hO2Q:y!%5'2:j!%5'@!v,$O4O2S:zO!%5',!s^$:zO3dg03ZT!z9$VQ!%>iF9zQ9y!#4t$:dQ:e!{7/BO2S:!#Jg&:b!s?,:O2S:|Q:cO4S:}!sY/DO2S:~Q:aO4S;0!~dC!#6=$S;1Q:KQ:LO4S;2Q:MQ:PO4S;3!}o38!%5_%;4O2S;5O2S;6!sz0:RQ6BQ:TO4Q:VQ!#48$O4S;7p+02e!#V0$dQ5OfA!%?0-pB012R!yp%Q!yk'g03[lS;8O3!%6c&hQ5uQ:lQ1:Q:nO3!s?/6yO3!y0-101Q:xg03\QQ:qQ6gQ:tQ:vQ62!{E$!&$e%Q:tO!&k'&:vO2O9O!%Z6%Q5fQ;8Q5gQ5hQ!%Yu/!&=}&!%Yh,;9O1S;:!%>,%;:!|J$;;O2S;<O!%Yf54I!sp$!}D%;=O2S;>!%Y[&S;?!tP&!w:+2VQ;<O2O2Q;!$dO$;Q;>O2S;@!s~%Q;>Q;>O3e!%6K24nO2!sa'78!sn+6!%C3$!uV$!%<J&;;O3O3S;AQ5x!s?$h!s9%!%Ym&;AQ;>!%Ym$!#>T/_!z0$p!#>Y4=p!#>Y&3p!#>YR!#U|+cp+02`!#>T+aOHS;BQ!yd&Q:u!ye5!%WzK!#7^4!s%-;9O!#7=+;C!s3,!s9'D!s95E!#7c%;E!xo%FQ!%Wu-!#7W-!sd$!#7W51tQ!t:$2O3Q;;O4S;G!%D]&!|k$!~,/;3Q!}15!}d%!y4%H!}<6I!vV%!#6e4!#72+O2S;J!}\7!#6Q/;FO2S;K!#6Q1:uO2Q;K!#6Q2;F!#6Q@!u\$O4O2S;L!#6Q-!s^$;L!su$!%NG%!#6RJ:7Q:!#Ti$!uw$WO4Q:QQ:U!#6#-EO2S;MQ;3O4S;N!#6#A!#7H%S;O!#7K&S;PQ:{Q:}O4S;Q!#6#29!#Jr%;RO2S;SO2S;T!tp1ZQ6\Q:\O4Q:^Q:`!#Uc+fQ!wG%eQ5OfB!#5}3W!}C%!%Mu,;BQ!xH'!x%7!#@X<3!{o7!|D2!{o$S;U!{V5V!s95W!{i'W!{i%Xg03]mQ6aQ4D!%MX:!sn$!sT$Y!%N>5!tG$2O3Q6dO5S;Z!{v&!{0;!u<-!#?N';[O!{B-\!{B7S;]!{E1XO2S;^!{E2;JO2Q;^!{E4X!{EBZ!{E+_!{E0XO1Q;_!#>p$^Y!%Lu,fA!#:w%;5Q6rO3S;`Q4yQ5Fg03`8Q1:g03`a!s-%a?f0O1O4i2`2bs!y8$`p+03D!|<'!%La+Q6wg03b?!vy$;Q;Yf!#aW&!{e/;QQ!zi5;H!zi0S;a!#3W$bO5!zq%!t~&JQ!%Lj&e!%Lj$B!%Lj3;]O2S;cg03boQ1efAQ;4fMQ4y!u+%;`fNQ2!%AL3L!#@i$1!#:k$1Q;`!#?u%72O2S;dQ2QQ;4Q6j!%J{';`!}D,;4!$mT$;eO2S;f!s?&;d!sS8!#<'$!#@k$g!$fy%Q;fQ77Q;5!%KN&Q78!s|'O6!$n;&;Q7:Q;e!th';O2S;h!$n2%;hQ;eQ7>!#Ay$!$n2'O6Q7?!u>%!%Jz%!%Jo%:Q7AQ;cO1O;!#?y,5!#?y/2S!#?Z%!%xC$S;iO2S;j!#?Z/!vV%!#?D'k!#?D2;4Q;!#dP$;k!tm,2SO3Q!$r0+t!$s%$!sU%!t;%g03dN!sF&9C!%BG$;l!#[L&;Q4m!#6b$!tH%VS;m!#Yw%9CQ!s2&;!zf+!tz-E!%su0!u5%!%sZ%p!#?S&D!#@|+9CO2g03djS;n!y:'6Q;lg03fFS;oQ9C!s8$2QQ;R!$-i$0O6i2a1!#[x$a!v%-g!v%'!xK%!s3$!#Ad'5!#Ad,iO3S;pO3S;qQ5x!y,&;i!#Ag-qp+03C!#Ai5!}T$Ep!#An4>p!#An&4p!#AnR!#pl+dp+02a!#Ai+bOHQ;!s@$fQ!#5S$!#9N0Q!%rbX!#R3$!#8L0r!s95s!#8_&s!z_%tQ!%rA:!sd$!%rA8!t:$2O3Q;iO4S;u!#AJ0!#4i0:~Q!#4J$!uh%!#@x4!#8\0v!v/5!#@x2tO2S;w!#8Y2\O2Q;w!#8Y3t!#8YAu!#8Y'x!#8Y/tO1Q;x!#@xV9}Q9|!#@x%^Q:_O4Q:~Q:]!#@x-FO2S;yQ;QO4S;z!#OyB!#An$S;{!#Aq&S;|!#At&S;}Q!%gf1;1Q;HQ:LO4!#PF+~!wH'gQ!w%%fQ5OfC!#@Z5!|k&SQ;pO!{X$Df0O5!#5H'!|:$!#5J0V!#5J&!%#<$<0!}h$!#3K&g03fgS<1Q1!$iR$gLS<2!#;p$h1O2S<!$co$hVS<!|t$FO1!#3w'!#4N%M!#4s+!sn$Q4mQ!sj$!yd-!%ft$2S<5O3Q!sp3V!#54+E!tg+!sr%f0Q!sY8!&&;&!s>%EO1!#5I&!s8,!sB-!#5S+MO2Q!#5N$E!#5<&9M!#7S$;oQ9M!s;$6q!$K}&!#4q+<0O3S<6O3S<7Q77!sD&h!s>$!#4s'!uu%<7Q<3!u&+EO1!#5'5a!uE$p!#504?p!#50&5p!#50R!#~v+ep+02b!#5'+cOHS<!#w&&!{8/;}Q;MQ!z>%S<9!zA=!#5M3!#5P-<Q!&uF4S<:!#4z%<!#U7$<;g03ij!#O&5!sc$2O3Q6b!w-&<!#4a%!t`'!xm+!|&7S<=!#40/<;O2S<>!#402vO2Q<>!#402<;!#40@!tY$O4O2S<?!#40-!s^$<?!#N&W2Q:O!#40%MQ:NO4!wJ$2!#40-GO2S<@Q;}!#hfC!#4{%S<A!#4~&S<B!#5%&S<CQ;!$&j0;OQ;H!#^t$!#NL%!xj%Dp+02h!#\_$gQ5OfD!#4+5!{G%!|-+FQ<6O3!{T/FO1f0O5g03jVQ1eQ<8Q<=Q8Jg03kjQ!+C}4Q!,$^\!|U$O9!#}_&Q1RQ1pQ10O2S<E!|m~!|m+g03mCS<FQ4tQ<EQ!,&0HQ1W!tu%f0O3O6i2b1r!v{$bg03n_S<GQ2VO!&ms%2cQ<=ORS<Hg040>!um,Q9Mp!#@O&eg041VQ<=O1S<IO6g042TS<J!zS&2g!s/~!s/H?Q1?!s/$AQ1A!s/$E!s%$L!|\$W!$3tM:!{R'K!|8,JO2S<L!|]%!s;+RO2S<M!s_-!#o8%<N!sL/VO2S<!|k24!|>$!sR$P!sP,NO2S<Q!sv-d!sJ&RO4S<S!s{/X!$/bB3HO2S<T!u$2PO2S<U!t0-^!t0&V!sL/TO2S<W!v54!#sN%<X!sP,LO2S<Y!sJ-[!sJ&ZO4S<[O4S<\!$3nK3IO2S<]!u%2QO2S<^!t1-M!t1&_!sL/UO2S<`!w'4!sR'a!sP,MO2S<b!sv-K!sJ&cO4S<d!s{/WO2S<e!u'9<@!s]&fQ;H!st-V!s=&g!so/SO2S<h!vo4Q!sR&i!sP,KO2S<j!sJ-S!sJ&kO4S<l!#\}'39!#5a%XO1p+038Q5OfU!#GS,!&Uc&3X!u@$p+03V!vG$!,'~$!vx$p+03Pf>f=f<f;f:f9f8!$3[$Gp!#5/9!$#K1!#5>$f6f5f4f3OOf2!td,f1Q5Of0!#8,,!%D~$kf1O1!s0$!#7:^!#6M$!$@4$f0!#5lRQ1rO3S<mO6S<np!v>'Up+034O@Q1L!$6v,!$AA,!s'$7!#Ro$WQ<F!,8u%42nS<oQ1eQ4t!sH&O4Q<G!#AO'35f0f>O5!#|?$O2O2i2c2m!$Wm$cO2i2d3fc!s5%dO2i2e2F!s4%eO2i2f2t!$1D$fO2i2g2t5!s4$gO2i2h2t!$-{$hO2i2i2t!#F7$iO2i2j2a!$J\$jO2i2k2a!sl%kO2i2l2a!sl%lO2i2m2a!sl%mO2i2n2a!sl%nO2i2o2a!#=-$oO2i2p2a!'EZ$p!#=D%PO2i2q2t!s4%qO2i2r2t!sJ%rO2i2s2t!%=_$sp+03BQ!#9%~!#9%H!#8xm!#B?$S<pQ!#4f&<^Q<_O4Q<`Q<dO4Q!#3F1<f!~J,OO2S<qQ<gO4Q<hQ<lO4S<r!#6,-<\Q!#901<PQ;HQ<RO4Q!#9p'<NQ<LQ<KO4S<s!#3$+8!}B&W!#3$$7Q5OfT!#3$6!~{-p+03!|m$S!#3'&P!tx$!#3'6!~~Lp+03=!#3'5W!#3'~!u<$2p!#Ba'f0Q!~I%!u_$!#3I$!~I4!#C4+!s'$6!~I%V!~I'Q!~D/6!~D44!~D3!{]$!%Qf&d!s-&!$bb&f!s-&g!s-&h!s-&i!s-&j!s-&k!s-&l!s-&m!s-&nO!}M+!s-$!}G-!s-$q!s-&!ti$A!},~!},B!||d<AQ!#@V&<UQ<VO4Q<WQ<[O4!|',<SQ<MQ<sO4S<t!|P0rQ!#>U1<a!|P$c!}b%!s:&_Q<]Q<pO4S<u!|P,7!zg&V!|P%6Q5OfS!|P7!|K3p+03Rp+03Q!|S%Op+03N!|S7!|NLp+03<!|S6V!|S~!|S%!ur$!#L1$!|S+!ub$!u]$2!|S4!#L\+!$We$!|S%U!|S85!|S43!|S~!|SVp+03@!|K~!|K9!|Bd;{!#Ew&Q!#9X1!{u,<dQ<^Q<uO4S<v!|B0tQ!#It1<X!|B$Z!}9%!s:&VQ<TQ<AO4S<w!|B,6!zV&U!|B%5Q5OfR!|B7!|=8p!#9h'p+03Np+03M!|E7!|@Lp+03;!|E6U!|E~!|E%!{\$!#UK$!|E+!s?$!u`$1!|E4!#Uv+!s'$4!|E%T!|E84!|E42!|E~!|ENQ;>!|;~!|;0!|2eO!#T3&Q<Q!#B1'<s!#9V$!{K&[Q<UQ<wO4S<x!|20vQ!#O71<i!|2$k!}%%!s:&gQ<@Q;{O4S<y!|2,5!zC&T!|2%4Q5OfQ!|27!|,Gp+03LQ;!|36!|-Lp+03:!|36T!|3~!|3$2op!#^S'!|3+!uf$!ua$0!|34!#^~+!s'$3!|3%S!|383!|341f0Q;!|4~!|4C!w8$!|-~!{}i1!#Y,&Q<b!#A^'<u!#99$!{>&lQ<qQ<yO4S<z!{}0x!#K]+!s8&N!{}$K!|t%!s:&RQ;yQ;OO4S<{!{},4!z5&S!{}%3Q5OfP!{}7!{xGp+03KQ;!{Q$I!|$3!{{Lp+039!|$6S!|$~!|$%!{q$!#gP$!|$+!ui$P!|F$!|$4!#g{'!s'%2!|$%R!|$82!|$40!|$~!|$?!w0$!{xy!{od:Z!#cy&Q<Y!#A3'<wO!#T%-sQ<QQ<{O4S<|!{o0z!#J|+!s8&_!{o$p!|f%!s:&cQ;MQ;1O4S<}!{o,!#oM&R!{o%2Q5OfO!{o7!{jGp+03J!{o&Hp+03G!{r1!{mLp+038!{r6R!{r~!{r%mp!#p?'!{r+!ul$O!|8$!{r4!#pj+!yw$1!{r%Q!{r81!{r3!t2$!{r~!{r4!w$$!{jp!{aeR!#hk&Q<j!#@b'<yO!#S:-uQ<bQ<}O4S<~!{a0|!#JC+!s8&V!{a$A!|X%!s:&!|l$:ZO4S=0!{a,!yk'Q!{a%!yn$N!{a7!{\Gp+03I!{a&!#iI,!{d/!{_Lp+037!{d6Q!{d~!{d%l!{4+n!{d+!uo$N!|&$!{d3!#yK,!sQ$0!{d%P!{d80!{d4n!{d~!{d/!vx$!{\g!{Seb!#w_&!#du&!#7z&!#RK,wQ<YQ=0O4S=1!{S0~!#Id+!s8&gQ;HQ;!se$!#r#&<kQ:QQ:RO4S=2!{S,!$2[&P!{S%0Q5OfM!{S7!{NGp+03H!{S&!#eq2!{V,!{QLp+036!{V6P!{V~!{V%k!z~+m!{V+!ur$M!{t$!{V4!$%v+m!#7e%!sX$!{V72o!{V4m!{V~01!}s$38!{N^!{EeN!#{y&!#cj&!#7^&!#Q^,yQ<jQ=2O4S=3!{E/=1!#I++!sQ&R!{E$O!|<%!s:&KQ:{Q:bO4S=4!{E,0!yI&O!$5g$oQ5OfL!{E7!{@Gp+03G!{E&!#dc7!{H'!{CLp+035!{H6O!{H~!{H%j!zk+l!{H+!uu$L!{f$!{H4!$2;+!s'$n!{H%N!{H8n!{H4l!{Hz!vh$!{@U!{7e_!$-5&!#b_&!#7B&!#Pp,{Q<LQ=4O4S=5!{703!#HL+!sQ&c!{7$1!|-%!s:&p!$;:&S=6!{7+2o!y8&N!{7%nQ5OfK!{77!{2Gp+03F!{7&!#cU<!{:%!{5Lp+034!{:6N!{:~!{:%i!z]+k!{:+!ux$K!{X$!{:4!$RC+!s'$m!{:%M!{:8m!{:4k!{:r!v`$!{2L!{%eW!$2G&!#aV&!#6~&!#P&,}Q<]Q=6O4S=7!{%05!#Gl+!sQ&!$`X$Z!{x&B!zp,n!xn&M!zp%mQ5OfJ!zp7!zkGp+03E!zp&!#b:Pp!zn@p+033!zs6M!zs~!zs%h!z>+j!zs+!u{$J!{9$!zs4!$t{+!s'$l!zs%L!zs8l!zs4j!zsj!tX$!zkC!zbee!$>~&!#`;&!#6Q&!z=,=0!z/'S=8!zb07!#F{+!zb&k!zb$R!{Y&|!zb,m!x]&L!zb%lQ5OfI!zb7!z]Gp+03D!zb&!z]op!#hv+!ze3L!ze~!ze%g!z0+i!ze+!u~$I!{'$!ze4!%<8+!yB%!ze%K!ze8k!ze4i!zeb!tP$!z]:!zTeL!$BO&!#^x&!#5|&!z/,=2!yy'S=9!zT08!#F2+!zT&K!zT$b!{K&P!zT,l!xL&K!zT%kQ5OfH!zT7!zOGp+03C!zT&!zOtp!#^[+!zW1K!zW~!zW%f!yz+h!zW+!v%$Hp+02g!zW4!sQ%!s'+j!zW%J!zW8j!zW4h!zWZ!tH$!zO1!zFe\!$Kr&!#]]&!#5`&!yy,=!yk+S=:!zF09!#EA+!zF&p!zF$!$Y[,!zF'k!x;&J!zF%jQ5OfG!zF7!zAGp+03B!zF&!zAyp!#Tj+!zI/J!zI~!zI%e!yl+g!zI+!v+$Gp+02f!zI4!sQ%!s'+i!zI%I!zI8i!zI4g!zIR!t@$!zA$!z8eT!$O;&!#\B&!#5D&!yk,=6!y]'S=;!z80:Q<!$~D0<A!z8$!$mw,!z8'j!x&&I!z8%iQ5OfF!z87!z3Gp+03A!z8&!z3~p!#Jx'!z;-I!z;~!z;%d!y^+f!z;+!v/$Fp+02e!z;4!%j$+!y0%!z;%H!z;8h!z;4f!z;J!t8$!z3$!z&\c!$]c&!#[#&!#5$&Q<TQ<C!yq0;Q<@!sd0;{!yq$!%6d,!yq'i!w`&H!yq%hQ5OfE!yq7!ylGp+03@!yq&!yl~!yl$p+02j!'pM$!u:-!yt~p!$fK&!%pF$!yt+!v2$Ep+02d!yt4!%pq+!xq%!yt%G!yt8g!yt4e!ytB!t0$!yl$!yc4!$kd%!v7&G!xK%!$kl2!xK,!$[lK!xK&!xF~!xF$p+02i!xK%!u:7!xN6!sB$!xQg!$jA$p+02d!xQ+!v8$!vp$c!xQ4!sQ%!s'+f!xQ%F!xQ8f!xQ4d!xQ:fCQ!&}d$6WQ<=!wo,!$TXK!wo&!wj~!wj$p+02h!wo%!$vsB=<!wr/f!wrga!w=+cfC!wr&!v;$Cp+02bO@S==!wu2!$qJ+!$qO$f!va$E!wu$S=>!wx3efCO4S=?!w{0cfC!w{$S=@O2S=AO2S=BO2S=C!%Qc$6WQ=<!&5i$!uc,=!tb$DQ8JQ==Q=BQ8J!uZ&!u:A7!~6&!$\W$CQ1PO3S=D!s<$!-X~:!s`%!-_-+<nO3S=!#3$$[!%oR6!s_/aO2S=FO3S=G!sW'!-Ko/!sY+_!sY/O3S=H!%sR+=FO2S=IQ1bQ:@!s:$SQ<n!{H%S=JO2S=KO2S=LO2S=MO2f6!v7$DQ=Mp+02Y!s4$EQ=Lp+02U!s4$GQ=Kp+02Q!s4$HQ=Jp!+&W'!#:n$O4O4!sC$>Q=Ap!,\N%!x`;!xe%4tQ<Ff;g044EQ9MO!&RW$eQ<!%m%$7M!,7t$!vf$QO<!t+$?Q=@g044f!&kQ%efCO3Q8Jg046AQ!-N9~ocks!zE4C!wl$LQ1gg047[Q4kO1S=NQ1X!$j@-=O!&Ne$=O!+iq%S=P!yp'pQ<mQ1JO3S=Q!-[8%O2S=R!{%&!%Wi%g0488S=SQ=OO1O3S=T!-tH$p-0Q<m!-KB~!-KB&!x<$fDQ2VQ<mOBQ3]n10112Q00021012M00!%4G%;>Q1!%26&;>f0!%1|';@Q=SQ;=O1g049M!s0$!%>R+>Q=SQ1q!%1x$=!&E&%!xc$PQ=R!%{t%!{=,cO2S=UO!%{]&=IO1S=VQ2QQ:A!%{]$=WO2S=X!%{]8=IQ=!'^F&=VO2Q=UQ=W!%{]J:@!t4$!%^Z$AO!%{]4LO4S=YQ=X!%{`on!y3%ZO1S=!,AJ'qQ=!&~{$=\!%{cC!~d$S=]O1S=^!sg-]!sg%_Q!,C2$4jO2Q!,B|'!s4$!,B|$4kO!,B|&=`!&;0%!,B<$!,Bd$4j!,Bd+!xc$3!,B[/!se,pB1!sC$!%}$2f4Q3aO1Q=`!+F64!&@>$!&@:+!&?_Tg04:_Q10Q!,+~%TQ12!+={$3S=aO2Q4<!&l@%;=O2S=bO!'$@F=bQ4RQ=a!&P\'!%~J:!#30$Q=N!t,$Q2^Q;=!~p&f!&}X$;i2t!,7E$2!s7%!,:@$!'#H1u!,7h%9!s7$u!sO-!%~bs!u#'!#5#+V!s/'JQ;=O4O3S=!,'3%=c!uC&eQ=Pe!}p$!#5%&!|9$pQ1JO2f!#8}'!s$OQ<H!sx$!%}{,aQ<I!#@d$!'ng$<IO2S=d!&|>%<Ip+02bQ9MO4S=eO2f5!t`$dQ=efQg04;BQ1!#:-$2b!%>X%4JO2Q9Mf3f7Q!}s_=[Q!}B2=^Q=_!+dzK!+deD!+cu,!&HNWA!&h++5AQ4]O3S=f!{SIf!&I1/!+d[Q5!#Ar$gf1Q9B!#7b$9B!&G=$!+dR?3WO2!#GQ&1R!+dR~!+dR58!zE+Bi2v3sf!s]%vOB!s-'!s0'!&CQ%:JQ!%x`2Q4DQ:uQ!%wG2p+!%wD4O3eOBi2w4Kstk!s~$wi2x4Kec!~q%xi2y5KART!s5%yi2z5Kenv!&2\$zi2{4Ksf!,B0${i2|4H!s4'|!s+$a!s2%i2}4Hfr!%#I$}i2~5H!sk%012~!&IK11!&IK+!sc$2i303MUopB2130i315H!t^'31i324H!t{&32i332m!s2%3i343Hst!s3$4i352WM!s2$5i362MU!s2$6i373zh!wH$37i383dS!wy$38i399diet_hull!s9$9i3:3dHd!s3$:i3;3dH!s@%;i3<3dH!ub$3<i3=3zhT!s3$=i3>4zhS!tb%>i3?4zhL!s4%?i3@2C!xr$3@i3A3Hmi!s3$Ai3B2H!xT$3Bi3C3zh!s3%Ci3D3zhS!s3$Di3E3zhL!s3$E!y,,i3F2FR!s<$!z&$34!s2,2apB0!s2$012U!w>+1!w>,!#BB$!sF$ai3G2ST!sX$G!sR7!wj/!t2$!}A$36i3H4KAR!ux%Hi3I4Kenv!s4$Ii3J3Kec!s3$J!+jQ/hp!+M49Fp!+L}&<p!,%qQ!,3z,lp+01i!#Gz'1j!,'n'!tB7Ip!+NP5!+OU%Cp!,6>~!,6>3!,'o%lOSO3ep+02Df0O!#5E$!+P_$f1p+01MO!#5S$^i3K5H!,0A&3K!x#=i3L3Esp!wQ$Li3M4Hseg!s4$Mi3N3_H!xu$3N!s}%!xo?!yC%O4Hlo!sZ%O!yEBai3P3R!tJ&P!u-'Q4Htop!sg$Q!~r?!t=%R3Hrt!sS$R!tjES4Hsp!tj%S!sTC!sL$4!u8Cp!}`&T3Lcw!sY$Ti3U5Lcse!u9%U!u9EV6Labov!wp%V!sVEW5Lmono!sU$W!sUEX6Ltrans!sV$X!sVEY5Lrefl!sU$Y!sUEZ4Lloc!sT$Z!sTE[4Lp!xK&[!sTE\5Lpush!sU$\!xME]4Lown!sT$]!sTE^5Lperm!sU$!{>F_5Ls!xC'_!sUE`4Lstk!sT$`!sTEa3Lmi!sS$a!z0Ci3b5Hcal!wg%bi3c4HAR!#7F$ci3d3Hf!wT%di3e3Hl!y>%ei3f3He!s@%f!tE$Ni3g2H!s2$3g!wREh3Hbd!sS$hi3i3Hc!s`%i!s`Ej3Hc!t|%j!sSEk5Hli!{r&k!vWEl3Ht!wZ%l!sSEm4Henv!sT$m!sTEn2Σ!sR$ni3o2!vf&oi3p1!|Y%pi3q1!vo%q!sZ$Si3r2!wC&ri3s1F!s1$!%xQ$!w:%g!s+$!{7$2ii3t3s11!sK$ti3u3s1!tK$3ui3v2s9!s2$vi3w2s8!s2$wi3x2s7!s2$xi3y2s6!s2$yi3z2s5!s2$zi3{2s4!s2${i3|2s3!s2$|i3}2s2!s2$}!tN$j!s+$!,%?$!we$2!,6W$!,6R$!ue$2!vy$2Pi3~2s!tw%~i402s!tv$4!vI%!us%!%Vb$si412!wW%41i422g!s2%2i432s!s2%3i442ra!s2$!%EQ$Oo").
Qed.

(** At an arm's entry (the frame popped, the jump done): gzclose's registers, the handle in a0, memory [m1] after the
    frame's store. *)
Definition gcl_atJ (g : G) (pcj : Z) (s : St) (m : mem) (c : Cl) (lo : Z) (Σ : rts RT)
    (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) : machine_state -> Prop :=
  fun ms => exists (m1 : mem) (a1 a2 a3 : word),
    ms = entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz (addr (g_self g))) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           t3 t4 t5 t6 F fc pcj m1
    /\ env c s m1 (owned (Some g)) sp tp lo /\ frame c s s m m1 sp [] /\ mem_inv bsegs m1 /\ ART RT Σ m1
    /\ stk bsegs m1 lo (bv_unsigned sp) /\ keeps bsegs (fp_of addr (owned (Some g))) m m1 /\ errno_cellA m1.

(** A handle: its mode (behind its shadow check) picks the arm. *)
Lemma gclA_jump : forall (g : G) (file : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT),
  env_A addr env cl_live cl_frames RT Σ c s m (owned (Some g)) sp tp lo ->
  atf (Some g) file s m a0 -> errno_cellA m -> api_ok (Some g) ->
  lo <= bv_unsigned sp - stack_of FGzclose -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  evt bsegs (gcl_atJ g (if g_mode g =? GZ_READ then 0x8cfd4 else 0x9b4ac) s m c lo Σ ra sp gp tp t0 t1 t2 s0 s1 a4 a5
               a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc)
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
              0x98788 m).
Proof.
  intros g file ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ [Henv [Htp [Hlive [Hcl [Hcf Hbd]]]]] [Hf Ha0] Hec Hapi Hlo HART Hcall.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hrt.
  assert (Hseg : 0x627000 <= lo) by (pose proof (af_sp0_range RT AF Σ m HART) as R0; unfold SEGTOP_A in R0; lia).
  assert (Esp : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (apply unsigned_lit; lia).
  pose proof Hf as Hf0. destruct Hf0 as [[Hfile _] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  unfold GZ_STATE_SIZE in Hhi. cbn in Hfile. subst file a0. gz_ok_parts Hgok.
  unfold entry_st. rewrite ?gzw_wz.
  pose proof (keep_intro _ Hec) as Kec. clear Hec.
  pose proof (keep_intro _ Henv) as Kenv. clear Henv.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (keep_intro _ Hf) as Kf. clear Hf.
  pose proof (munch_refl [(bv_unsigned sp + -16, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  carve_frame 16%nat Hst.
  apply (rw_cells_split_CB bsegs _ _ [] 16 junk [] [8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into mf end.
  unfold keep in Kenv, KART, Kec, Kf.
  assert (Hec0 : errno_cellA mf).
  { apply (errno_munch m mf _ Kec MU WM). cbn [disjoint_from]. split; [unfold TP_A; lia| exact I]. }
  assert (HART0 : ART RT Σ mf).
  { apply (af_frame RT AF Σ m mf (bv_unsigned sp + -16) KART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin'. apply Ha. left. lia. }
  pose proof (Lssep _ _ _ _ _ _ _ Kenv) as Hssep.
  assert (Hk0 : keeps bsegs (fp_of addr (owned (Some g))) m mf).
  { apply (disj_all_keeps bsegs _ _ m mf MU WM). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr (owned (Some g))) m mf).
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [| exact I]. lia. }
  destruct (Lown c s m mf (owned (Some g)) sp tp lo Kenv MUo WM ltac:(assumption)) as [Henv1 Hfr1].
  pose proof (stk_of_rw_cells bsegs _ _ _ FR) as Hsfr. cbn [cells_size csize Nat.add Z.of_nat] in Hsfr.
  change (Z.of_nat 16) with 16 in Hsfr. replace (bv_unsigned sp + -16 + 16) with (bv_unsigned sp) in Hsfr by lia.
  assert (Hstk1 : stk bsegs mf lo (bv_unsigned sp))
    by (apply (stk_merge bsegs mf lo (bv_unsigned sp + -16) (bv_unsigned sp)); [exact Hst| exact Hsfr| lia]).
  (* the head after the frame's store (which misses the state block) *)
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m mf _ g Kf
                (proj1 (Hapi g eq_refl)) Hk0) as Hf0.
  pose proof Hf0 as Hf1. destruct Hf1 as [[_ Hrel] _].
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  unfold gz_head in Hhead.
  assert (Hin : In (addr (g_self g), GZ_STATE_SIZE) (rt_live RT Σ)) by (inversion Hlive; assumption).
  pose proof (af_acc_live RT AF Σ mf _ _ HART0 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ mf _ _ HART0 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  pose proof (af_client_consts RT AF Σ mf HART0) as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, SHB in G1, G2.
  rd Hacc mf (addr (g_self g) + 24). hb (addr (g_self g) + 24).
  pose proof (keep_intro _ Henv1) as Kenv1. clear Henv1.
  pose proof (keep_intro _ Hfr1) as Kfr1. clear Hfr1.
  pose proof (keep_intro _ HART0) as KART0. clear HART0.
  pose proof (keep_intro _ Hstk1) as Kstk1. clear Hstk1.
  pose proof (keep_intro _ Hk0) as Kk0. clear Hk0.
  pose proof (keep_intro _ Hec0) as Kec0. clear Hec0.
  (* beqz a0: a handle *)
  zstep. br K.
  (* B twin: the UBSan handle-alignment arm (and r,<state>,7; bnez r -> unimp), not taken by Hal *)
  assert (Hal : addr (g_self g) mod 16 = 0) by (pose proof (Halign c s m _ sp tp lo Kenv) as Fal; cbn [GzContracts.owned gz_allocs fp_of map] in Fal; inversion Fal as [|? ? Hh _]; exact Hh).
  zstep. zstep. brf KA; try (exfalso; rewrite land7_mod_b in KA; lia).
  (* the shadow base; the check on mode passes; the mode *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. brf K2.
  (* each arm: ld ra; add sp,16; j *)
  all: zstep; zstep; zstep.
  all: unfold keep in Kenv1, Kfr1, KART0, Kstk1, Kk0, Kec0.
  - (* not reading: gzclose_w *)
    assert (Eb : (g_mode g =? GZ_READ) = false)
      by (apply Z.eqb_neq; unfold GZ_READ; intros E; apply K2; rewrite E; reflexivity).
    rewrite Eb. apply evt_done. unfold gcl_atJ, entry_st. do 4 eexists. split; [reflexivity|].
    split; [exact Kenv1|]. split; [exact Kfr1|]. split; [assumption|]. split; [exact KART0|].
    split; [exact Kstk1|]. split; [exact Kk0| exact Kec0].
  - (* reading: gzclose_r *)
    assert (Hm : g_mode g = 7247) by (first [lia | apply mod64_int_eq_l in K2; [lia|lia|lia]]).
    assert (Eb : (g_mode g =? GZ_READ) = true) by (apply Z.eqb_eq; exact Hm).
    rewrite Eb. apply evt_done. unfold gcl_atJ, entry_st. do 4 eexists. split; [reflexivity|].
    split; [exact Kenv1|]. split; [exact Kfr1|]. split; [assumption|]. split; [exact KART0|].
    split; [exact Kstk1|]. split; [exact Kk0| exact Kec0].
Qed.

Theorem gzclose_okA : gzclose_stmtAr gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                        env frame cl_live cl_frames rd_eof wr_ok RT nstep fk_of cr_of lv_of Cc Kc phi PHI0.
Proof.
  unfold gzclose_stmtAr, call_contract_Ar. intros f file Hroom Hmod Hapi.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv (Hat & Hrok & Hwok & Hec) _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  rewrite Hpc in HA. pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & Hsp16).
  destruct f as [g|].
  2: { (* NULL *)
    change (gzclose gops gfuel None) with (gret gops (@None G, Z_STREAM_ERROR)). rewrite gret_mret.
    apply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc (cfg_model cf) _
             (gcl_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo file (None, Z_STREAM_ERROR) s) cf
             Hms HAp).
    - intros ms <-. exact (gclA_null file ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                             s11 t3 t4 t5 t6 F fc m c s lo Σ Henv Hat Hec Hlo Hfc HART Hcall).
    - intros c' H. destruct (asta_unpin RT Σ PMc _ _ c' H) as [HA' _].
      exists Σ. split; [exact (asta_true RT Σ PMc _ c' HA')|].
      split; [reflexivity|]. split; [cbn [fst cr_backo cr_close]; lia|]. split; [reflexivity|]. split; [reflexivity|].
      split; [lia|]. exact (live_keep_refl _ _ _). }
  (* a handle: to the arm's entry *)
  change (cr_close cr_of Cc Kc phi PHI0 (Some g))
    with (if g_mode g =? GZ_READ then cr_of FGzclose_r
          else cr_flusho Cc Kc phi PHI0 (cr_of FGz_init) (Some g) + cr_of FGz_error) in Hcr |- *.
  pose proof Henv as [Henv0 [Htp [Hlive [Hcl [Hcf Hbd]]]]].
  pose proof (Hmod g eq_refl) as Hmd.
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _
           (gcl_atJ g (if g_mode g =? GZ_READ then 0x8cfd4 else 0x9b4ac) s m c lo Σ ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6
              a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc) cf Hms HAp).
  { intros ms <-. exact (gclA_jump g file ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                           s11 t3 t4 t5 t6 F fc m c s lo Σ Henv Hat Hec Hapi Hlo HART Hcall). }
  intros ms1 c1 (m1 & a1' & a2' & a3' & -> & Henv1 & Hfr1 & Hmi1 & HART1 & Hstk1 & Hk1 & Hec1) HA1.
  pose proof Hat as [Hf Ha0]. pose proof Hf as [[Hfile _] Hok]. cbn in Hfile. subst file a0.
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m1 _ g Hf
                (proj1 (Hapi g eq_refl)) Hk1) as Hf1.
  assert (HenvA1 : env_A addr env cl_live cl_frames RT Σ c s m1 (owned (Some g)) sp tp lo)
    by exact (conj Henv1 (conj Htp (conj Hlive (conj Hcl (conj Hcf Hbd))))).
  assert (Hcall1 : call_ok RT Σ m1 sp lo).
  { unfold call_ok. split; [exact Hstk1|]. split; [exact Hsp0|]. split; [exact Hrt|]. split; [exact Htop| exact Hsp16]. }
  assert (Ea0 : wz (addr (g_self g)) = wz (addr (g_self g))) by reflexivity.
  unfold gzclose. destruct (g_mode g =? GZ_READ) eqn:Eb; try rewrite Eb in HA1; try rewrite Eb in Hcr.
  - (* reading: gzclose_r *)
    assert (HA1r : ASTA RT Σ (WalkB.pin PMc (cfg_model cf))
                     (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz (addr (g_self g))) a1' a2' a3' a4 a5 a6 a7 s2 s3 s4 s5
                            s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc (pc_of FGzclose_r) m1)) c1)
      by (rewrite Hpcr; exact HA1).
    eapply implMA_mono.
    { exact (HR (Some g) (addr (g_self g)) Hapi ra sp gp tp t0 t1 t2 s0 s1 (wz (addr (g_self g))) a1' a2' a3' a4 a5 a6
               a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 c s lo Σ (WalkB.pin PMc (cfg_model cf)) c1 HenvA1
               (conj (conj Hf1 Ea0) (conj Hrok Hec1)) (Forall_nil _) ltac:(lia) Hsp Hfc
               (pin_fdfs_only PMc (cfg_model cf) Hfd) (pin_mat_stable PMc (cfg_model cf) Hms) HART1 Hcall1 Hceil
               ltac:(lia) ltac:(lia) ltac:(lia) HA1r). }
    intros r s' c' (Σ' & HA' & Hfr' & Hcr' & Hsp0' & Hvs' & Hlv' & Hlk').
    (* the handle is gone (gzclose_r's R), so the refund is 0 *)
    assert (Enr : fst r = None).
    { destruct (ASTA_unpack RT Σ' _ _ c' HA') as (ms0 & [Hpost0 _] & _).
      destruct Hpost0 as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 & _ &
                          _ & _ & _ & _ & (_ & _ & _ & Hnone & _)).
      exact (Hnone g eq_refl ltac:(apply Z.eqb_eq; exact Eb)). }
    exists Σ'.
    split; [| split; [exact Hfr'| split; [rewrite Enr; cbn [cr_backo]; lia| split; [exact Hsp0'| split; [exact Hvs'|
             split; [lia| exact Hlk']]]]]].
    eapply asta_mono; [exact HA'|]. intros ms' [Hpost Haft].
    eapply (gcl_post_of ERRNO_IV _ (addr (g_self g)) Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s s' m m1 lo
              r ms' Hfr1 (fun x H => H)).
    2: exact Hpost.
    2: exact Haft.
    intros m2 a0' _ (Er0 & Hrng & _ & Hnone & Hec2).
    pose proof (Hnone g eq_refl ltac:(apply Z.eqb_eq; exact Eb)) as En.
    split; [split; [exact Er0| rewrite En; exact I]|]. split; [exact Hrng|]. split; [exact En| exact Hec2].
  - (* writing: gzclose_w *)
    assert (Hw : forall g', Some g = Some g' -> g_mode g' = GZ_WRITE).
    { intros g' E. injection E as <-. destruct Hmd as [E|E]; [| exact E].
      exfalso. rewrite E in Eb. discriminate Eb. }
    assert (HA1w : ASTA RT Σ (WalkB.pin PMc (cfg_model cf))
                     (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz (addr (g_self g))) a1' a2' a3' a4 a5 a6 a7 s2 s3 s4 s5
                            s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc (pc_of FGzclose_w) m1)) c1)
      by (rewrite Hpcw; exact HA1).
    eapply implMA_mono.
    { exact (HW (Some g) (addr (g_self g)) Hroom Hw Hapi ra sp gp tp t0 t1 t2 s0 s1 (wz (addr (g_self g))) a1' a2' a3'
               a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 c s lo Σ (WalkB.pin PMc (cfg_model cf))
               c1 HenvA1 (conj (conj Hf1 Ea0) (conj Hwok Hec1)) (Forall_nil _) ltac:(lia) Hsp Hfc
               (pin_fdfs_only PMc (cfg_model cf) Hfd) (pin_mat_stable PMc (cfg_model cf) Hms) HART1 Hcall1 Hceil
               ltac:(lia) ltac:(lia) ltac:(lia) HA1w). }
    intros r s' c' (Σ' & HA' & Hfr' & Hcr' & Hsp0' & Hvs' & Hlv' & Hlk').
    exists Σ'. split; [| split; [exact Hfr'| split; [lia| split; [exact Hsp0'| split; [exact Hvs'| split; [lia| exact Hlk']]]]]].
    eapply asta_mono; [exact HA'|]. intros ms' [Hpost Haft].
    eapply (gcl_post_of ERRNO_IV _ (addr (g_self g)) Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s s' m m1 lo
              r ms' Hfr1 (fun x H => H)).
    2: exact Hpost.
    2: exact Haft.
    intros m2 a0' _ (HRf & Hrng & Hnone & Hec2).
    split; [exact HRf|]. split; [exact Hrng|]. split; [exact Hnone| exact Hec2].
Qed.

End Gzclose.
