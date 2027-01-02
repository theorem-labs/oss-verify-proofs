(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/bzip2/bzip2_compress_target/proofs/lib/K/AS/SymStepR.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import PropExec CatExec SeqExec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_SymStepR () := KReplay.lz_vm "#$/-I47Corelib4Init9Datatypes4list00I4ELinuxProcessSemantics?!s<2<MemImageType7Segment00C!se:5Riscv7Prelude5bvmapK!tY+7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00!vY<6option!v[=!ut%5Instr5msize!st45Logic2eq!vb=!wI3>!s|$!sE+:fetch_wordK!txC1!xu=bool!tR\8is_ecallK!t-A2!tN=prod!vhJinstr!vh/!y^4Z!zPDDecodeC:d!s-$_anyK!tiA1K!tiM7!{I>Z02!w'[store_okC99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only2AS8PropExec6v_addi!t,{4getrC!|~@9bv_signed!tSsSymStepR;!}=$_bytes!zkB1C3!tz%7tactics<f_equal_helpK!#6O@2!u_A7Z_to_bv!sLA;bv_un!v/&!sP@:bv_extract!#6]?1!u,B!sF3!#4M+1!|}>N!#5,93and00!u0A5bv_eqC!se78eq_ind_!yKB7bv_wrapC56Stdlib6ZArith6BinInt1Z6shiftr!sF<4of_N!t2A?!t2&_!t:'4!sr&9micromega;ZifyClasses;rew_iff_rev!tE,N!tE+Nat1N2le!ta<2le!t1B5mkrel!sg34Znat3N2Z6inj_leI!sk5:ZM!sv,!s[$!|m$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#9<<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sound!sXA=!sX0C!xO<4find!#:q?1!{/<:!}2%_0!}|CC!#4p+!#5JI@!#6B%!sU-!#<FH6BvBase=!sf$l!#8[B3nat!#D{-!sE71!#=iY@word!tT/I!snY>machine_resul!#IEM!sn2=!sn'state!#D=[Bdrop_access_report!t_[!sk0!t_\D!#Cm%exec!tf&esK!vBh1!#LiH;bvmap_empty!#HuC!#DPZ=!#J%+_ov!skZ6ms_mem!sdZ>!tQ%tail_any!u?afailureK!{{i1K!zBh!~J[=memory!z=&!uJj2!snj3!#H>z<resv_inval_w!t3r7CatExec6wbytes!w^Z7ms_reg!se[8ms_f!sf^9ms_pc_val!}f^regK!#WoC!#IR84True!{;\!v[%sv!se^fcsr!uq_om!#V3@3Sem4cor!#:m\Cinterp_eff!#93'C!tBEexecK!tiJ!wF[<!#4J%value!tbE6c!{Q@!sO,7c!{;A!u6/_pc!tHJ!y>=!sO0!y$^?!wf&d_rang!wmC!#[L&Bis_!|;$ed_illeg!}C=!tw,5is_x0!z:E3eff!z9\=ov_read!#DL&!#E[>!#^O=!#cw+!tWL!#GK%@!#Ep&_to_word!u?Z@!wV$_meets_vva!xO[<write_to_memK!wCI8!#Jf@6bv_add!{{Freg_get!ykB!#Cx%4sext!tpJ!#MV<3eqb!zJFlow32!tfI6bv_!s{$!#8[56!#Yh$!#a8z=!tI%0_!|I$!#e#G!#jT$1!#cy{b_npc4!#@#yC!zk/_!#@4$!ulN2!tesSeqExecA!#go$!~5%low16!tcN3!tc~!tc/32!tcN4!y6{9b_addsext!#4^Y5ms!#;f=!scB4step!#Hhz5mkstR!#q#Gamoop!#qSH6awidth00!#p=MF!#f8<modulo!#5WD9amo!yR%!xx{3rdn!wQ{:amo_n!u5~ec6regup!#pe|load!#P[%!t2{!xR$!~N$!t0{?amo_!#46,C!#f1;neg!#=,E;amo_aligned!#>HI6!sNJ7!#@=Eamo!#Pf>!#>U09!#]7$setK!~EN!#=/|ov_rdn!tZO!#vqA4BvWf".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Instance asanreflect_fx : PropExec.FPState := PropExec.fx0.
Import ListNotations.
Open Scope bv_scope.

Definition mkstR (regs : bvmap 5 word) (pc : word) (mem rom : word -> option byte) (rv : option word)
    : machine_state :=
  {| ms_regs := regs; ms_fregs := bvmap_empty; ms_pc_val := pc;
     ms_svc_pending := None; ms_resv := rv; ms_fcsr := Z_to_bv 32 0;
     ms_mem := mem; ms_rom := rom |}.

Definition resv_inval_w (rv : option word) (a : word) : option word :=
  match rv with
  | Some r => if Z.eqb (bv_unsigned r) (bv_unsigned a) then None else rv
  | None => None
  end.

Definition load_result (sz : msize) (sx : bool) (bs : list byte) : word :=
  match sz with
  | SZ1 => if sx then sext 64 (bv_extract 0 8 (le_bytes_to_word bs))
           else zext 64 (bv_extract 0 8 (le_bytes_to_word bs))
  | SZ2 => if sx then sext 64 (bv_extract 0 16 (le_bytes_to_word bs))
           else zext 64 (bv_extract 0 16 (le_bytes_to_word bs))
  | SZ4 => if sx then sext 64 (bv_extract 0 32 (le_bytes_to_word bs))
           else zext 64 (bv_extract 0 32 (le_bytes_to_word bs))
  | SZ8 => bv_extract 0 64 (le_bytes_to_word bs)
  end.

Definition eff_sx (sz : msize) (sx : bool) : bool :=
  match sz with SZ8 => false | _ => sx end.

Definition msize_bytes (sz : msize) : nat :=
  match sz with SZ1 => 1 | SZ2 => 2 | SZ4 => 4 | SZ8 => 8 end.

Definition amo_msize (wd : awidth) : msize := match wd with AW => SZ4 | AD => SZ8 end.
Definition amo_nbytes (wd : awidth) : nat := match wd with AW => 4%nat | AD => 8%nat end.

Definition amo_store_bytes (op : amoop) (wd : awidth) (bs : list byte) (src : word) : list byte :=
  match wd with
  | AW => Z_to_le_bytes 4 (bv_unsigned (amo_val op (bv_extract 0 32 (le_bytes_to_word bs)) (low32 src)))
  | AD => Z_to_le_bytes 8 (bv_unsigned (amo_val op (bv_extract 0 64 (le_bytes_to_word bs)) src))
  end.

Ltac stepR_pipeline Hfetch Hecall Hdecode :=
  unfold mkstR;
  step_pipeline Hfetch Hecall Hdecode;
  cbv beta iota zeta delta [amo_aligned amo_bytes ms_fregs ms_fcsr];
  rewrite ?bv_eqb0_is_x0.

Lemma stepR_opimm_gen : forall segs regs pc mem rom rv w op rd rs (imm : bv 12),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (OpImm op rd rs imm, 4%Z) ->
  RiscvSemantics.step segs (mkstR regs pc mem rom rv) =
  MachineOk (mkstR (if bv_eqb rd 0 then regs
                    else regupd regs rd (alu64 op (getr regs rs) (sext 64 imm)))
                   (v_addi pc 4) mem rom rv).
Proof.
  intros segs regs pc mem rom rv w op rd rs imm Hfetch Hecall Hdecode.
  stepR_pipeline Hfetch Hecall Hdecode.
  unfold getr; rewrite ?bv_eqb0_is_x0. unfold regupd.
  destruct (is_x0 rs); cbv beta iota;
    destruct (is_x0 rd); cbv beta iota;
    rewrite ?b_npc4; reflexivity.
Qed.

Lemma stepR_shiftimm_gen : forall segs regs pc mem rom rv w op rd rs (sh : bv 6),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (ShiftImm op rd rs sh, 4%Z) ->
  RiscvSemantics.step segs (mkstR regs pc mem rom rv) =
  MachineOk (mkstR (if bv_eqb rd 0 then regs
                    else regupd regs rd (alu64 op (getr regs rs) (zext 64 sh)))
                   (v_addi pc 4) mem rom rv).
Proof.
  intros segs regs pc mem rom rv w op rd rs sh Hfetch Hecall Hdecode.
  stepR_pipeline Hfetch Hecall Hdecode.
  unfold getr; rewrite ?bv_eqb0_is_x0. unfold regupd.
  destruct (is_x0 rs); cbv beta iota;
    destruct (is_x0 rd); cbv beta iota;
    rewrite ?b_npc4; reflexivity.
Qed.

Lemma stepR_op_gen : forall segs regs pc mem rom rv w op rd rs1 rs2,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Op op rd rs1 rs2, 4%Z) ->
  RiscvSemantics.step segs (mkstR regs pc mem rom rv) =
  MachineOk (mkstR (if bv_eqb rd 0 then regs
                    else regupd regs rd (alu64 op (getr regs rs1) (getr regs rs2)))
                   (v_addi pc 4) mem rom rv).
Proof.
  intros segs regs pc mem rom rv w op rd rs1 rs2 Hfetch Hecall Hdecode.
  stepR_pipeline Hfetch Hecall Hdecode.
  unfold getr; rewrite ?bv_eqb0_is_x0. unfold regupd.
  destruct (is_x0 rs1); cbv beta iota;
    destruct (is_x0 rs2); cbv beta iota;
    destruct (is_x0 rd); cbv beta iota;
    rewrite ?b_npc4; reflexivity.
Qed.

Lemma stepR_opimm32_gen : forall segs regs pc mem rom rv w rd rs (imm : bv 12),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (OpImm32 rd rs imm, 4%Z) ->
  RiscvSemantics.step segs (mkstR regs pc mem rom rv) =
  MachineOk (mkstR (if bv_eqb rd 0 then regs
                    else regupd regs rd (sext 64 (alu32 ALU_ADD (low32 (getr regs rs)) (sext 32 imm))))
                   (v_addi pc 4) mem rom rv).
Proof.
  intros segs regs pc mem rom rv w rd rs imm Hfetch Hecall Hdecode.
  stepR_pipeline Hfetch Hecall Hdecode.
  unfold getr; rewrite ?bv_eqb0_is_x0. unfold regupd.
  destruct (is_x0 rs); cbv beta iota;
    destruct (is_x0 rd); cbv beta iota;
    rewrite ?b_npc4; reflexivity.
Qed.

Lemma stepR_shiftimm32_gen : forall segs regs pc mem rom rv w op rd rs (sh : bv 5),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (ShiftImm32 op rd rs sh, 4%Z) ->
  RiscvSemantics.step segs (mkstR regs pc mem rom rv) =
  MachineOk (mkstR (if bv_eqb rd 0 then regs
                    else regupd regs rd (sext 64 (alu32 op (low32 (getr regs rs)) (zext 32 sh))))
                   (v_addi pc 4) mem rom rv).
Proof.
  intros segs regs pc mem rom rv w op rd rs sh Hfetch Hecall Hdecode.
  stepR_pipeline Hfetch Hecall Hdecode.
  unfold getr; rewrite ?bv_eqb0_is_x0. unfold regupd.
  destruct (is_x0 rs); cbv beta iota;
    destruct (is_x0 rd); cbv beta iota;
    rewrite ?b_npc4; reflexivity.
Qed.

Lemma stepR_op32_gen : forall segs regs pc mem rom rv w op rd rs1 rs2,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Op32 op rd rs1 rs2, 4%Z) ->
  RiscvSemantics.step segs (mkstR regs pc mem rom rv) =
  MachineOk (mkstR (if bv_eqb rd 0 then regs
                    else regupd regs rd (sext 64 (alu32 op (low32 (getr regs rs1)) (low32 (getr regs rs2)))))
                   (v_addi pc 4) mem rom rv).
Proof.
  intros segs regs pc mem rom rv w op rd rs1 rs2 Hfetch Hecall Hdecode.
  stepR_pipeline Hfetch Hecall Hdecode.
  unfold getr; rewrite ?bv_eqb0_is_x0. unfold regupd.
  destruct (is_x0 rs1); cbv beta iota;
    destruct (is_x0 rs2); cbv beta iota;
    destruct (is_x0 rd); cbv beta iota;
    rewrite ?b_npc4; reflexivity.
Qed.

Lemma stepR_mul_gen : forall segs regs pc mem rom rv w op rd rs1 rs2,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Mul op rd rs1 rs2, 4%Z) ->
  RiscvSemantics.step segs (mkstR regs pc mem rom rv) =
  MachineOk (mkstR (if bv_eqb rd 0 then regs
                    else regupd regs rd (mul_div op (getr regs rs1) (getr regs rs2)))
                   (v_addi pc 4) mem rom rv).
Proof.
  intros segs regs pc mem rom rv w op rd rs1 rs2 Hfetch Hecall Hdecode.
  stepR_pipeline Hfetch Hecall Hdecode.
  unfold getr; rewrite ?bv_eqb0_is_x0. unfold regupd.
  destruct (is_x0 rs1); cbv beta iota;
    destruct (is_x0 rs2); cbv beta iota;
    destruct (is_x0 rd); cbv beta iota;
    rewrite ?b_npc4; reflexivity.
Qed.

Lemma stepR_mul32_gen : forall segs regs pc mem rom rv w op rd rs1 rs2,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Mul32 op rd rs1 rs2, 4%Z) ->
  RiscvSemantics.step segs (mkstR regs pc mem rom rv) =
  MachineOk (mkstR (if bv_eqb rd 0 then regs
                    else regupd regs rd (sext 64 (mul_div op (low32 (getr regs rs1)) (low32 (getr regs rs2)))))
                   (v_addi pc 4) mem rom rv).
Proof.
  intros segs regs pc mem rom rv w op rd rs1 rs2 Hfetch Hecall Hdecode.
  stepR_pipeline Hfetch Hecall Hdecode.
  unfold getr; rewrite ?bv_eqb0_is_x0. unfold regupd.
  destruct (is_x0 rs1); cbv beta iota;
    destruct (is_x0 rs2); cbv beta iota;
    destruct (is_x0 rd); cbv beta iota;
    rewrite ?b_npc4; reflexivity.
Qed.

Lemma stepR_lui : forall segs regs pc mem rom rv w rd (imm : bv 20),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Lui rd imm, 4%Z) ->
  RiscvSemantics.step segs (mkstR regs pc mem rom rv) =
  MachineOk (mkstR (if bv_eqb rd 0 then regs else regupd regs rd (v_lui (Z.shiftl (bv_signed imm) 12)))
                   (v_addi pc 4) mem rom rv).
Proof.
  intros segs regs pc mem rom rv w rd imm Hfetch Hecall Hdecode.
  stepR_pipeline Hfetch Hecall Hdecode. unfold regupd.
  destruct (is_x0 rd); cbv beta iota;
    rewrite ?b_npc4, ?b_lui; reflexivity.
Qed.

Lemma stepR_auipc : forall segs regs pc mem rom rv w rd (imm : bv 20),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Auipc rd imm, 4%Z) ->
  RiscvSemantics.step segs (mkstR regs pc mem rom rv) =
  MachineOk (mkstR (if bv_eqb rd 0 then regs else regupd regs rd (v_auipc pc (Z.shiftl (bv_signed imm) 12)))
                   (v_addi pc 4) mem rom rv).
Proof.
  intros segs regs pc mem rom rv w rd imm Hfetch Hecall Hdecode.
  stepR_pipeline Hfetch Hecall Hdecode. unfold regupd.
  destruct (is_x0 rd); cbv beta iota;
    rewrite ?b_npc4, ?b_auipc; reflexivity.
Qed.

Lemma stepR_jal_link : forall segs regs pc mem rom rv w rd (imm : bv 21),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Jal rd imm, 4%Z) ->
  RiscvSemantics.step segs (mkstR regs pc mem rom rv) =
  MachineOk (mkstR (if bv_eqb rd 0 then regs else regupd regs rd (v_addi pc 4))
                   (btgt pc (bv_signed imm)) mem rom rv).
Proof.
  intros segs regs pc mem rom rv w rd imm Hfetch Hecall Hdecode.
  stepR_pipeline Hfetch Hecall Hdecode. unfold regupd.
  destruct (is_x0 rd); cbv beta iota;
    rewrite ?b_npc4, ?b_addsext;
    reflexivity.
Qed.

Lemma stepR_jalr : forall segs regs pc mem rom rv w rd rs1 (imm : bv 12),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Jalr rd rs1 imm, 4%Z) ->
  RiscvSemantics.step segs (mkstR regs pc mem rom rv) =
  MachineOk (mkstR (if bv_eqb rd 0 then regs else regupd regs rd (v_addi pc 4))
                   (v_jalr (getr regs rs1) (bv_signed imm)) mem rom rv).
Proof.
  intros segs regs pc mem rom rv w rd rs1 imm Hfetch Hecall Hdecode.
  stepR_pipeline Hfetch Hecall Hdecode.
  unfold getr; rewrite ?bv_eqb0_is_x0. unfold regupd, v_jalr.
  destruct (is_x0 rs1); cbv beta iota;
    destruct (is_x0 rd); cbv beta iota;
    rewrite ?b_npc4, ?b_jalr; reflexivity.
Qed.

Lemma stepR_branch_tk_gen : forall segs regs pc mem rom rv w c rs1 rs2 (imm : bv 13),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Branch c rs1 rs2 imm, 4%Z) ->
  branch_taken c (getr regs rs1) (getr regs rs2) = true ->
  RiscvSemantics.step segs (mkstR regs pc mem rom rv) =
  MachineOk (mkstR regs (btgt pc (bv_signed imm)) mem rom rv).
Proof.
  intros segs regs pc mem rom rv w c rs1 rs2 imm Hfetch Hecall Hdecode Hc.
  stepR_pipeline Hfetch Hecall Hdecode.
  unfold getr in Hc; rewrite ?bv_eqb0_is_x0 in Hc.
  destruct (is_x0 rs1); destruct (is_x0 rs2);
    cbv beta iota; rewrite Hc; cbv beta iota;
    rewrite b_addsext; reflexivity.
Qed.

Lemma stepR_branch_ft_gen : forall segs regs pc mem rom rv w c rs1 rs2 (imm : bv 13),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Branch c rs1 rs2 imm, 4%Z) ->
  branch_taken c (getr regs rs1) (getr regs rs2) = false ->
  RiscvSemantics.step segs (mkstR regs pc mem rom rv) =
  MachineOk (mkstR regs (v_addi pc 4) mem rom rv).
Proof.
  intros segs regs pc mem rom rv w c rs1 rs2 imm Hfetch Hecall Hdecode Hc.
  stepR_pipeline Hfetch Hecall Hdecode.
  unfold getr in Hc; rewrite ?bv_eqb0_is_x0 in Hc.
  destruct (is_x0 rs1); destruct (is_x0 rs2);
    cbv beta iota; rewrite Hc; cbv beta iota;
    rewrite b_npc4; reflexivity.
Qed.

Lemma stepR_fence : forall segs regs pc mem rom rv w a b c d e,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Fence a b c d e, 4%Z) ->
  RiscvSemantics.step segs (mkstR regs pc mem rom rv) = MachineOk (mkstR regs (v_addi pc 4) mem rom rv).
Proof.
  intros segs regs pc mem rom rv w a b c d e Hfetch Hecall Hdecode.
  stepR_pipeline Hfetch Hecall Hdecode. rewrite b_npc4. reflexivity.
Qed.

Lemma stepR_fencei : forall segs regs pc mem rom rv w a b c,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (FenceI a b c, 4%Z) ->
  RiscvSemantics.step segs (mkstR regs pc mem rom rv) = MachineOk (mkstR regs (v_addi pc 4) mem rom rv).
Proof.
  intros segs regs pc mem rom rv w a b c Hfetch Hecall Hdecode.
  stepR_pipeline Hfetch Hecall Hdecode. rewrite b_npc4. reflexivity.
Qed.

Lemma stepR_load : forall segs regs pc mem rom rv w sz sx rd rs (imm : bv 12) bs,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Load sz sx rd rs imm, 4%Z) ->
  rdn segs mem (v_addi (getr regs rs) (bv_signed imm)) (msize_bytes sz) = Some bs ->
  RiscvSemantics.step segs (mkstR regs pc mem rom rv) =
  MachineOk (mkstR (if bv_eqb rd 0 then regs else regupd regs rd (load_result sz sx bs))
                   (v_addi pc 4) mem rom rv).
Proof.
  intros segs regs pc mem rom rv w sz sx rd rs imm bs Hfetch Hecall Hdecode Hread.
  stepR_pipeline Hfetch Hecall Hdecode.
  unfold getr; rewrite ?bv_eqb0_is_x0. unfold regupd.
  unfold getr in Hread; rewrite ?bv_eqb0_is_x0 in Hread.
  destruct sz; cbn [msize_bytes] in Hread; cbv beta iota delta [load_val];
    rewrite ov_rdn, b_addsext, Hread; cbv beta iota; rewrite b_npc4;
    destruct sx; destruct (is_x0 rd); cbv beta iota; reflexivity.
Qed.

Lemma stepR_store : forall segs regs pc mem rom rv w sz (rs1 rs2 : reg) (imm : bv 12),
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Store sz rs1 rs2 imm, 4%Z) ->
  RiscvSemantics.store_ok segs mem
    (v_addi (getr regs rs1) (bv_signed imm)) (msize_bytes sz) = true ->
  RiscvSemantics.step segs (mkstR regs pc mem rom rv) =
  MachineOk (mkstR regs (v_addi pc 4)
    (wbytes mem (v_addi (getr regs rs1) (bv_signed imm))
            (word_to_le_bytes (msize_bytes sz) (getr regs rs2))) rom
    (resv_inval_w rv (v_addi (getr regs rs1) (bv_signed imm)))).
Proof.
  ltac2:(KReplay.run1z (kr_t_SymStepR ()) [] "#&oBp%1p%2p%3p%4p%5p%6p%7p'2g0000S10g000PO1g001Og002;S11g002YS12g003>S13g003cS14O1O1O1S15g004HS16Q11Q13!s%4!sO$S17O1S18O1S19O1S1:!s<%;O1S1<O2S1=Q1<Q1<g004kS1>Q!sv&!sX$?O1S1@O1S1ApB1!ty$BQ1BQ1>Q1<O1S1C!sU':O1S1DO1S1Eg005MS1F!sA$5O1S1GQ1GQ!tv02!tm&!t[%H!up$69S1I!t%$EO1S1Jg006SS1Kf:f8O2g007US1LQ1Ef4O2O3Q1Ig0087S1Mg008WS1Nf5!so$9WS1O!sG$Q1>g00:7S1Pg00:WS1Qg00;CS1RO2S1SO1S1Tg00;aS1Uf6O1Q1LQ1Sg00<RS1VQ1QQ1Rg00=2S1Wf5f4f3f2O4g00=^S1XQ!v{%YO!t_'Q!tZ$><S1Zf=f:g00?<S1[g00@[S1\f<f5!u@$B8S1]Q1Hf3O2!s7%`S1^f6O1!t'$DDS1_O3!w\%DdS1`Q10Q!wO%aQ1ag00EAS1bQ1@g00EaS1cQ1?g00FGS1d!s1%G1S1eQ1;g00GZS1fQ1?f0O4O2S1gO2S1hO2Q!sh$Q!sc$Q1dQ1;f0O2S1iO2S1j!tf$H8S1k!tH&lQ1lQ1`!sY$aQ1a!y$'m!sn%O1S1nQ1nQ1hQ1jg00HXS1o!sT$m!sQ%Q1n!s{$I2S1pQ16f0O1Q16f1!w|$IP!v_$6f2O1f1f0!vo&RQ1d!w<$2!s/%1O2S1qO3S1r!s|'!sL'2f1!sL%2f0!wW+6f3O1!sA$3!u#'sQ1r!sB&4O1!t'$!sB&g00Ikf2!tM%f0n20010!s#$12!s-%0i202b2pB0120i212b1!s2$1i221n!s1$2Q!uT3Q1spB1120!s+$1!s+$2f0!w=$!wC+?Q!wv$Q!wq%1!wq%tO2S1u!wi0!uw$vO2S1wg00JOS1x!zc%JmS1y!sN$tO2!v1$IQ1Rf0!t+'!sj-2O2S1zO2O2O3i231z!u/$3Q!sq$Q!sl&v!sl-!s:'!tv42!{b$2f0O3!sj5g00KSS1{Q1vg00L3S1|Q1fO1O2!t%4!z8%}!t6'zO2S1~!sz3v!t^4}O2Q!sN,g00LQ!s>$?!tA%M?g00MjS2!w2%?!z=$NFS21Q1X!#5:$22Q22O2S!sd$Nb!x&$RQ20Q1|Q21g00OGQ1?Q22Q1o!s@$!sS$4!s:&24O<f<!xR%AQ1kg00OgS25O1Q10Q2!#4>$PSQ1R!s0$Q1!s0+Og00R3S26!s8'R^g00S=S27Q27g00S]S28g00T=!xM%Th!tM,9g00UKQ29O4g00V2O7g00VRQ!st&Q2!#6/$W4f0f!u/%MQ1_O2!#4Q'Wff0!|b%_O3dg00XR!t4%Y1S2:f1O3O4i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6Q23f0i277__arith!s<$7i283rom!s3$8O4O4Q!x}$Q2:!tp$YOQ1vO1O6Q1tg00Z3!{h16!z0'w!sT$ZeS2;!zZ'!sC,uO2Q!s>&tO2O6O4i291H!tB$9O8!uv$aQ1lO2O8!ux$ag00[TS2<g00\QS2=g00]0S2>O1Q1gO2S2?Q2<Q2=Q!s9%iO2O3e!sa%Q2?g00]OS2@!sG'!#3t$S2Aei2:1u!zJ$:Q1<Q2A!~I$:!z~$JQ!#:[$9O2!s3$Ig00^WS2Bg00__S2C!xt$`fS2DQ2C!#;N$Q!sD$b0S2EQ2CO1O1S2Ff0g00c7S2GfAg00dCS2Hf@g00eJQ15Q1<O2S2If?g00f<!#=>$2Jf<!~_$D!w?$S2Kf>f=O8f0O3S2L!t;'Fg00f^S2M!su$gcS2NQ2Hf?Q2If>Q2Jf;Q2Kf=f<O8S2OO1S2Pf>O3Q!sh1haS2Qf@Q!sC,2BQ2C!sC%igS2R!sC+g00jlS2SQ!uV&g00l4S2TQ2Cf0!|]%m;S2UO1O3O2S2Vg00n@S2WQ!v/-Xg00oHS2Y!s;/Zi2;1xi2<3st'n10112;00031012<!#7n$=1w!s?,21112=01!s8GO2Q2S!uH$!v:%Q1[f>Q1YO2S2[Q2Jg010PS2\f;Q1[Q1\f?f8O2Q!#>0$6O2S2]O2S2^O2Q2Kg0125S2_f=Q2^Q2@Q1^f9O1!s]%7!#7I$f<O8O2S2`O3i2>1o!yx$>!yl$MQ1O!s+$I!w+%O1!s-$E!s1,CO1Q1MQ2Ff0Q!w0,Q!w'$Q2Hg013SS2aQ2OO1g014RS2b!s3$S2cg015RS2d!s6$!z~$<g016SQ2Og017QS2e!z1$XQ12Q18O1!si$84S2fO!#@i%18PS2g!t+'9OS2h!t+&iQ2Pg01:NS2j!s9$O8Q1kQ!x\'!yi$SQ2FQ1Uf:O1Q1P!#Bn$!uA&!u\$1Pg01;LS2kQ1BO2S2lO1S2m!z&$1<5S2nfCg01=@S2o!{g$!#@q$2pf1g01=gS2qQ2aQ2HfBQ2IfAQ2Jf>Q2Kf@f?O8S2rO1Q2bQ!s-%d!s-&h!s-&g!s-$O5O3Q2N!s2%3Q1PQ!t[$!tQ%>PS2sQ2l!tD%t!wG:?TS2u!#A=$1@=S2v!s2'gS2wf1O1!yk%ANS2x!sA&B7S2yf1O1f0Q2jQ2HfEQ2IfDQ2JfAQ2KfCfBO8O1O8g01B`S2zQ2lf2O2S2{O3O2i2?1ci2@2m'n20!{H'12112?12@Q2XQ2Zi2A6report!|P/112A!|P%B1pi2C1ii2D3isz!so&B!so'C12DS2|!z<%g01CgS2}!x9$!t+$n!#B:&20000S2~!|x2B00!sI-101!}+'s!~}$O2O2S30Q2W!vn&Y!s-$i2E1r!sp%E!~O'!t}$Q!|M%F1b!|M$F!|M$T!#Ig$Q!#Ib&Q1Wf8f7f6f5O4S31Q!#IS$!sO$!|pA!zk&f0Q2|Q!uB7Q!tz5!tu<!~?/g01D`S32f7!~#%!tVA2BQ!{e'EHS33!zH$BQ2mO1S34i2G1mpB112Gi2H1t!s1$HS35Q!sP%33Q34f!w/%m!z`$lQ1V!{7%f0f1O4!}X/S36!u@$!t&$7!uS$!s1$8Q37Q38Q38!v5$aQ34g01F0S39fFf3f1Q1pg01G5S3:f2Q2>g01GTS3;Q3:f0Q2>Q!s1e2>Q2=!s%:>O1O1S3<!s,%=!#Q>'3>i2I2p5i2J2p6n0112I!wb'J!s'$00Q3=i2K2p4!sE$K!sE'I!s'$00Q3<i2L2p3!sE$L!sE'K!s'$00!tM'i2M2p2!sJ$M!sJ'L!s'$00Q2>i2N2p1!sE$N!sE'M!s'$!sE&O2p0!sE$O!sE'N!s'$!sE$n!};'!s?$O1!sM%S3?!s?$2!}#%!zS$S3@O4!yI&34f6f1!#IR'f3g01H9f0O1O4O1f4!#;;%!y+'2tQ1bQ1PQ1<Q3:O2S3A!|S$<Q3:f3Q1pQ3:f4!w[$!tF5O4Q!#4>$0O2O3!ya%B!yH$7!#3o6S3CQ1M!y\%I9S3DfFf1Q3@O3!z#%!#3O0i2P2bs!}62P0!|J$34Q1ZfGf4f2!tq&3!tq:S3E!v910g01JAS3F!sc$2<Q3EQ1q!u6$2Q!u4AG!tr1100i2Q1ai2R1ki2S1v!tL$H00081112?10!s':3112212Q12R4!s1+S12RpB012G!s+$Hi2TCinterp_eff_accessesp?100012TQ1FQ33f9g01KES3HQ1?g01KmS3I!xi$M!x3$2f8O1!#;x$!#Da$3Jg01LRS3K!#@]$S3L!#7g13Mg01M<S3NQ1HQ1;f6O3O3S3O!#P?-!t-,7O1Q3JQ!sv$7O2S3P!sv3QO4g01MgS3R!#\`$Q2kf!tp$2kg01NOS3SQ1i!#R2$Q!u529!t,+@f9O2!t&3TQ!tu+7!zA%O2Q2qf@Q2I!sq%f!#S9$;!#C_$3UO3S3VQ2KQ2JO5!sQ,VQ2Kf<O5S3W!#:L2q!#DL$!st%>Q!si%XQ2Kf;O5S3Y!zb2E01O1S3ZO4Q3HQ11Q19O1S3[Q!v`/3[Q3QO4Q!sM+DQ3Og01NlS3\Q3QO1!sA,;Q3OQ3Q!s7$i2U2sz!z#$U000401!s$%f=O2!#@B-Q!#@38!sF$=f1f4i2V6c_regsi2W7c_f!s1%X4c_pci2Y6c_fcsri2Z!sM$s!{C%?00015012V12W12X12Y12ZS3]!t#+3!sN@^!sN$<f1f2!sN@_Q2J!sQ$Cf1f0!sQ@`!sN$Ef1f1!sN@af0f?O8Q!#An$!#Ac<!~Z7!#>2IS3b!#Jp12[!u?$!#Ja&MQ1<f0!{6$!}+2Q2]O2S3cO2!zY$_f=Q3c!#Je-M!#I&$OTS3dQ15f7Q!#I&$2:Q2fO3S3eO3S3f!t&$!}82!#KA+!#?x%!#Aj$MQ32!#dZ$!#?s/!u:B3M!ty&g!ty/g!ty3!u\&!tXDg01PA!tZ$f!tV&1MQ1Zf@!uw%!sy%O4Q1_!sX'f1!#3|%g01P]S3hf7!#Vw$!sa'?f<!w3+!#4O0>f7!#3H4i!#O7%5O2S3jO2Q1^f8!tB+!vH$<Q3gQ1<!#C9IQ!#Be336!#B$&!#B-2Q39fGf3!#;M$4Q!#;g&Q3DfG!#;b=!#;\>Hf4f2Q3EO4Q!#:P5!#:Ao!#:&2:Q3HQ1?f0!#8x88!#7q,8!wO5kO4Q!#8p-<!#8p$Q!#8k%v!#8#$A!#71+@!#71%l!#7t-!sF%lQ2Kf=O5S3m!#7t13W!#7U8n!#6k$3[!u4/3[Q!te%!sD&1Df0Q3\Q3kO1!s;,;f0Q3k!s6$!#7?5>!#7?H3]Q3^Q!#5O$3`Q3af0f@O8S3o!#4`~!~I,@!#XO%?Q1YO2!~P&!|W$3T!|0&7!#Ni$p!~W+>Q3p!~W&:O1Q3k!~>$=!#3p0F!}P$TQ1Uf;!#V{%!#Nf00f9f8f7O4Q!#q80Q1ZfBf?!~&0:!yY+Af:!yY3!tu&8!tu%qQ1^f1!~#-!}sxI!}s9I!}sZJ!}s~!}sB2!}s%!w50;!w5+Bf;!w5:9!w5%r!~R9!ww,B!ww5S3sO4S3t!~U0>!~U1d!s{$!tb-<!sx+Cf<!tb::!tb%u!s,%vQ2qfC!#3>+B!#3>%w!#3>-!sF%wQ2Kf?O5S3x!#D44B!si,A!si&yQ2Kf>O5S3z!#3]4S3{O1S3|!#3`&Q!vC/3[Q!ut%}Q!sH'1DQ3rQ3\Q3sO1S3~!s?,;!s?$s!s7$!#3i5@!#3i\BO8S40!#3i=S41!#3lmB!#3l%A!#H\$4!#3o&>Q3rO2S43!#3`%@Q3r!#3`%2O1Q3sO2O3f?!#3`$i2[3HokpB112[i2\7Hdecode!s7$\f9!#3w+:!#3w6g01RCS44!#[g$!#3}7A!#51$1^Q44!#>I0MQ1_Q1!#Z\J!~7%!#f/%!#Sy's!s+$!#Z3/Q3{Q3F!um&!#np,dQ1?Q3t!#ge$!#ZT-S45O2Q1bQ!#T^,!sc$!#Xf%4S46!#TK$Q45!#TL&!#3W3Q!xKu!xA%!x74!uH'!x8%S47!x;%S48!#Ej/BQ2_f?Q3q!u|5!#3e7!#P++A!#P+549!#zt$S4:O3Q1B!#a2B!|Q/!wk-!ww:f0!wW1;O2S4<!wZ&!wD,!s=$=!wG&!}MKAO8S4>!si&!tT>!#64'@!#64A>!vG+Ef>!#649<!vJ%?O2S4@O2S4AQ2qfE!#5L+D!#5L$4B!#67-!sF$!s9$fAO5!#644D!sf,C!sf&CQ2Kf@O5S4D!#6454Ef2!vx1FO2S4G!{T3!uU/=!uU+Df=!uU:;!uU%H!|2/I!wl'!t1$J!#V@%!#BL:!{wJ!{:+!#fx$a!{f/49O2S4KQ1a!zKq!|z'f0!#3-2LO2S4M!zU4!s=$N!zU;!z:G4EQ2_fBQ4Hf!#4K3OO2S4P!tC'!w++!s=$Q!w+mi2]1l!w1$]!#Ng%1[f@!#9R%R!#NqD!w'P!#@04!#??'f1!#?12!s8$f?!{w20!#?,&f0!#>w%!{f40S4SQ47!vm1T!#8:'!x/,T!#7|'!x+X!#3@3!~L,f3!~>3!s8$!~=40!~='f2!~/&!uD7U!y<'!{m/!#CT5D!#CT4S4V!#8|$W!v,1X!v,,!yq+X!v,'!}tlF!vB&!yYw0!yY4Q1[fB!zx&Y!wF'S4Z!sF+!s<$f1!yh;Q4!wK$0!wK9[!yi4\!yi6\!yij2!yi4Q1[fD!uT&]!uT,^!#97+]Q2Kf3!yx;Q1[fC!sf&_Q2Kf2!u^9`Q!yB3a!yB6a!yBk!#A162\f0!#FL%bQ2KQ!#@y&O3f=!{[$v!{d$M!ynpM!yk%!vo3!$'q$f2O2S4cO5S4d!#=60S4eQ2_fCQ4?!}T8!#<E+E!#<E4S4f!}T%g!w81h!#Eo44?!#<c-i!wN'h!z-=!#AN9DO8S4j!zIF!v/$2Q2qfG!yU&F!yU&k!#53-!sC$!s9%!vI%4O2!#@S2S4lQ2_fE!#?W/@!v8+Gf@!#?W9>!#?W$m!vy8?!sg-?!vy5n!#Ig4o!vv6m!vv,!vs'o!{Ct!yf+J!u5$Cf0Q2JQ4c!u&3p!{U$gfB!{U&0Q1o!{I,!st'!~,$4!#lO$J!sX$WfA!#J&$qO2!{|o!#3B&4_!#3x+r!#3#3s!#3#5s!zWTCO8S4t!zWE2qfF!zO&E!zO&u!tl,vQ2_fD!z#0!y>,F!y>5!z#&=!z#%w!z#8!#Ip+F!#Ip4S4x!}z%y!v31z!z&6w!}z/{!vI'z!#<fkqO3e!yHC!}[%1O2S4|!yR1}!yR~Q4|O5S4~!yR350!yR550!#<3=!y7N!y,%!uf%3O2O5S51Q!wm252!tN,!wW'52!wWl}O3en0112F01!#5a$pB212F!#:XsQ3vQ!#@x2!uq&0O2S5!#>U21S54Q2_fAQ3u!{Z8!#c>+C!#c>4S55!{Z$56!vk17!#YG5u!{Z-58!w%'7!xQ>0!#:;IQ3SQ1zQ4@O2Q4^Q!#=0359Q!#<G15:!x\,!#<1&5:!#8<s!wI+JQ2\Q53Q3uO2S5;Q2KQ56f@!#8'$S5<eQ5<epB012E!$X2$!}q6A!ss$R!ss&2JQ3qO2S5=Q!#[d$?Q3qQ4KO3S5>f>!~#$5?!~#t!tS+!#6e%5@Q5>!vy1A!xj6q!xj/B!w7'A!xj=3o!xjE4ZQ!z63C!tJ+!yx,C!xEk5?O3e!s@%>01!#GP$F01Q3lg01RoS5Df@O1O6Q4:f3Q49!s2$3F!w`&:O3S5Eg01TNS5FQ4:!s>$O3!#|]$2!#M+r=Q!#][43r!$1I&!#kE$y!#CE'3z!|A1Q3m!#\<55GQ5E!w71H!w7,!xE+H!w7%S5I!xH[!u<+?!u<64H!u<'!#9L$C!u<+4D!u<3x!u<7JQ3F!#5F%!#dG>55!#cx$!#Dj15K!yz6K!#3As!~L0f=!~K&LQ2KQ!~>,MO3e!#x%&!|r1Nf0!yoD2!#jx/Q5N!tL$mQ!w~$!#iU3!#o{B4>!#o`>5O!$20d5PQ!uh&!uM,5P!vQ8!vG%!#iv'@!#n=&Q49O2O3!v^%O3!#6q$[!s+$\!#oQDV9S5Q!#oQG5Q!#oQ~!#oQ:3<Q1dQ3[Q3}!zw7R!#7?5rQ3<O4S5S!{0'R!#7:'!#oG~!#oG@3<!#oB&5T!#oB%5U!#oB<!um+!#x_-!#nn'5V!#nn^!#nC'5SQ!#n8<!#Zp1!#j~44H!w-&WQ!#j8j!v0+!#j8,3<!#j3$5X!#j3\!#iV'5SQ!#iKK!#hn'5WQ!#hcj!uW+!#h^&!#hTs4SQ5T!|21Y!#8'+!{y+Y!#@5<!#lJG!#f4/3<Q!#e`%5Z!tI1[!tI,W!tI'[!#@JkU!#e`|4[!ve4\!ve6!#d@a4`Q!vP3]!vP6]!#<xs!#4X-bQ2KQ!#4C&!#bd~!#b'03<Q!#aW%5^!uy1_!#V[5?!#3r%`!v2'_!w@>!#a7E!#`B&!#_d$3<Q!#_855a!tW6m!tW$!tT'!#gPt!#_3,!#^o$5^!#^oR5Z!#XC%5b!#MBp4r!zm4c!zm6c!wa>!#X0E!#]|&!#]F$3<Q!#\r%5d!tI1e!wd6w!y=&f!tZ'e!#3skb!#\mE!#\c$!wF,g!wFr~!wF4h!wF6h!wFa51Q!w13i!t4,!vx+i!vxlg!#\6~!#\6%!#[W03<Q!#['&j!u`1k!#D~5u!yk&l!uq'k!w#>!#Z~E59Q!#5I2m!w#,!#58'm!#3bs!#ZY,!#ZN%j!#ZN+neQ5n!#ZNM!#ZC05XO3S5o!#O'&p!{_q5@Q5o!vP1q!wo6q!wo&r!va'q!wo=!#Z'J!y62!#l|+!x},s!{plp!#Z':Q!#Y~'5Vg01Ve!#Z%25VO3S5tQ5FQ5V!#Y|w5GQ5t!v'1u!v',!w9+u!v'%S5v!w<[!#Wr0!#Lw7!#Wm:w!wd6w!|Ut!#TB3!{^,x!#Wc0!zM%y!#W^Uy!t=$mQ!ve$!#Ql3!#VxgzQ!t}&!#Vx,z!u\>!#Vx05Q!#VxbXNS5{!#VxH{!#Vx~!#Vx;=Q1dQ1DQ3~!z&7|!#4/5rQ3=O4S5}!z;'|!#4/'!#Vx~!#VxA=!#Vx'~!#Vx%60!#Vx=!um+\!#3k$2O2S61!#Voh}!#Vob=O4S62!#Vok!v#+!#Vo-=!#Vo$63!#Vof}!#VoU62!#Vok!uW+!#Vo~5~!|%064!#7,+!{p'64!#<y<!#VoU=!#Vo&65!tI16!tI+62!tI'6!#8Pj!|E/!#Vov!ve27!ve67!veb`Q!vP38!vP68!#;zs!#Vo4~!#Vo~!#Vo7=!#Vo&69!uy1:!#PX5?!#3r%;!v2':!w@>!#VoT=!#Vo66<!tW6m!tW$!tT'<!w`t!#Vo369!#VoR65!#RO%6=O!#Vor!zm3>!zm6>!wa>!#VoT=!#Vo&6?!tI1@!wd6w!y=&A!tZ'@!#3sk=!#VoK!wF,B!wFr~!wF4C!wF6C!wFa51Q!w13D!t4,!vx+D!vxlB!#Vo~!#Vo8=!#Vo&6!$#S06F!#Du5u!yk&G!uq'F!w#>!#VoH!#5I2!$$r+!#58+H!#3bs!#Vo36E!#Vo'6IeQ6I!#Vo[63O3S6J!#N7%6KO!#Vor6J!vP1L!wo6q!wo&M!va'L!wo=!#VoI!y63N!wo,!x}+N!{plK!#VoD61g01Y:!#Vo26!tl$OQ5FQ61!#Voz6O!v'1P!v',!w9+P!v'%S6Q!#Voi!#Ln,55!#Ln$!#=>2R!w[6R!|Lt!#T03!{U,S!#Vf1!zD$T!#VfT6T!t=$mQ!v\$!#Vfw6UQ!t}&!tg,6U!u\>!#Vf1{!#VfbZcS6V!#VfG6V!#Vf~!#Vf;>!$:%&s!#Sr$W!z,3X!#4%5rQ3>O4S6Y!z>'!$c#'!#Vi~!#ViB>!#Vi&6Z!#Vi&[!#Vi=!up'!xN$2S6\O3S6]Q!#Vgd6Y!#Vgb!v{$^!#Vgl[!#Vg/!#T6x!wP'6WO3S6_!y[1`!#4b+!yJ+`!#:M<!#TCR!x</V!#62$S6a!tQ1b!tQ,^!tQ'b!#:jk[!#TK~Q!vm3c!vm6c!vmb`Q!vP3d!vP6d!#9_s!#TK3!}t'!#TK~!#TK-!yS/f!yS'e!v%1f!#N<5?!}^&g!v:'f!wH>!#TSQ!tb/n!#>C6!$hV6m!t_$!t\'h!wpt!#T[3!#X-->!#X-%!#TmR!#_?->!#_?'i!#Pb&jO!#U&s!{L2k!{L6!#|R>!#U&Q!x8/x!yt'l!tQ1m!x;6w!yt&n!tb'!#}$k6j!#U2L!wN+oO!#U2s!wN2p!wN6p!wNa51Q!w13!#}P+!vx,q!vxlo!#U2~!#U25!ys-55!#@T$rO3S6s!uk1t!#CI5u!yv&u!u|'t!w2>!#U=I!#631v!w2,!#5z'v!#4Ds!#U=3!#XH->!#XH%!#UO+weQ6w!#UO[!#4T%9!sr%x!#M$&yO!#UWs]!vj1!$nr53q!x1&!$j<&6z!x1=!#UWJ!yP2!#y^+!y?,|!|=ly!#UWD!#UH'\O3S6}Q5FQ6\!#UH{}!ut1~!ut,!w&+~!ut%S70!#UHe6r!#=n171!w7571!|Bt!#U34!{1'72!#U31>O4S73!#U3T73!t=$mQ!vG$!#U3w74Q!t}&!tg,74!u\>!#U306V!#U3@n0112G01!%PZ,3f!uC$Og01[OQ3M!&4Z$3O6pB212[Q!%hL$6Q3eO3Q3hf6!{&%fQ!%e_-!vbG!%Y_QE!%Y_8E!%Y_YF!%Y_~!%Y_9S75!%Yb%8!%Yb%!%uB$3i!%ts+5!}0%6!%L]86!$un'>f6!$un377O4S78!%YD/:Q!$kY5OO2O2S79Q!%u1'XQ!$k\'Y!$iF12qf>Q!%I9'=!%I9$7:Q2Kf:!%7'51O1S7;!%XA'!u@/3[Q!tq%<Q!sH'1DQ76Q3\Q77O1S7=!s?,;Q76Q77!s7$!%XA5<O!%XA[>!%rc?S7>!#Zkm!vX$1[f=!%+Z$7?Q!$jz$!%L+$\!%nP$Q3jO2S7@O2S7A!}{&<Q7@!}{%!%}W$\!x`%O2O3S7Bf;!#4x$C!~y2!|~?!z;476Q!yC:!y0+c!y0$i!%6,'!s9,f;!%OR6>Q2b!um'f=Q2Jf!y>$<f;O8S7DO1S7EQ7:Q2hQ!s4%F!yZ=G!yZ/7<Q!s7'!yI%7=!s7,!yA+G!yA<!xCg!w4P2nf?Q2oQ3UQ31Q!&?D$7DO1Q7EQ2d!s1&FQ2g!s1$!&>z&!v3%H!&>}0!%}a;u!&>Q$v!s,%!&>_&Q!&>Z$Q!&>U1AQ2If@Q2Jf=Q2Kf?f>O8S7IO1!%{Y~!vT,Uf9O1f2!#@^D!&Cs,9!#@n$!&Cs1!v}'BQ2oQ2pf!v|+IO1Q2b!s-&d!s-&h!s-&g!s-$!w-+IO1!w'wDQ2IfCQ2Jf@Q2KfBfA!&BZ$!w$X!sT&!&A}/!}W$FQ2}!v;$!&Au5!|Z2B!woTN!wo$!#EO2D!v,$Gf?Q7Df9O3O2!sV$S7JeQ7JeQ1Kf?f=O2f4!s_71!&O{%!sM$g01]1!{P&KO2Q2Gf@Q2Of0O3S7!&PO+Q2Mf?Q7HQ7KO3Q!s?0Q!s?1!t:$!s?$R!s?-2V!vx5!&OZ&!vC2!&OUL!~a3g01]nS7!tx$D!sF6Q7M!ug$^jS7Nf>f=f<f;f:O5!#H#%CQ7Nf>Q7?Q7Bf;Q7AO5O2O3ei2^3HsbpB212^!#C7-i2_6Hecal!%XD$_i2`6Hfetch!s6$`i2a3imm!s3$ai2b3rs!&c&$bi2c3rs!&c'$c!s+$U!s+$=i2d2rv!s2$d!s+$8i2e3me!sk%ei2f2p!sW%fi2g4regs!s4$gi2h4s!s4'ho").
Qed.

Lemma stepR_lr : forall segs regs pc mem rom rv w wd aq rl rd rs bs,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Lr wd aq rl rd rs, 4%Z) ->
  (bv_unsigned (getr regs rs) mod amo_bytes wd = 0)%Z ->
  rdn segs mem (getr regs rs) (amo_nbytes wd) = Some bs ->
  RiscvSemantics.step segs (mkstR regs pc mem rom rv) =
  MachineOk (mkstR (if bv_eqb rd 0 then regs else regupd regs rd (load_result (amo_msize wd) true bs))
                   (v_addi pc 4) mem rom (Some (getr regs rs))).
Proof.
  intros segs regs pc mem rom rv w wd aq rl rd rs bs Hfetch Hecall Hdecode Hal Hread.
  stepR_pipeline Hfetch Hecall Hdecode.
  change (if is_x0 rs then Z_to_bv 64 0 else reg_get regs rs) with (getr regs rs).
  unfold amo_bytes in Hal.
  destruct wd; rewrite Hal; change (negb (0 =? 0)%Z) with false; cbv beta iota;
    cbn [amo_nbytes] in Hread; rewrite ov_rdn, Hread; cbv beta iota;
    rewrite b_npc4; unfold regupd;
    destruct (is_x0 rd); cbv beta iota; reflexivity.
Qed.

Lemma stepR_sc_ok : forall segs regs pc mem rom w wd aq rl rd rs1 rs2 r,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Sc wd aq rl rd rs1 rs2, 4%Z) ->
  (bv_unsigned (getr regs rs1) mod amo_bytes wd = 0)%Z ->
  r = getr regs rs1 ->
  RiscvSemantics.store_ok segs mem (getr regs rs1) (amo_nbytes wd) = true ->
  RiscvSemantics.step segs (mkstR regs pc mem rom (Some r)) =
  MachineOk (mkstR (if bv_eqb rd 0 then regs else regupd regs rd (Z_to_bv 64 0)) (v_addi pc 4)
                   (wbytes mem (getr regs rs1) (word_to_le_bytes (amo_nbytes wd) (getr regs rs2))) rom None).
Proof.
  intros segs regs pc mem rom w wd aq rl rd rs1 rs2 r Hfetch Hecall Hdecode Hal Hr Hok.
  stepR_pipeline Hfetch Hecall Hdecode.
  change (if is_x0 rs1 then Z_to_bv 64 0 else reg_get regs rs1) with (getr regs rs1).
  change (if is_x0 rs2 then Z_to_bv 64 0 else reg_get regs rs2) with (getr regs rs2).
  unfold amo_bytes in Hal.
  destruct wd; rewrite Hal; change (negb (0 =? 0)%Z) with false; cbv beta iota;
    subst r; rewrite Z.eqb_refl; cbv beta iota;
    cbn [amo_nbytes] in Hok |- *; rewrite Hok; cbv beta iota;
    rewrite write_to_mem_wbytes, ?store_bytes_low32, b_npc4;
    unfold regupd, word_to_le_bytes;
    destruct (is_x0 rd); cbv beta iota; reflexivity.
Qed.

Lemma stepR_amo : forall segs regs pc mem rom rv w op wd aq rl rd rs1 rs2 bs,
  fetch_word segs pc = Some w -> is_ecall w = false ->
  decode_any w = Some (Amo op wd aq rl rd rs1 rs2, 4%Z) ->
  (bv_unsigned (getr regs rs1) mod amo_bytes wd = 0)%Z ->
  rdn segs mem (getr regs rs1) (amo_nbytes wd) = Some bs ->
  RiscvSemantics.store_ok segs mem (getr regs rs1) (amo_nbytes wd) = true ->
  RiscvSemantics.step segs (mkstR regs pc mem rom rv) =
  MachineOk (mkstR (if bv_eqb rd 0 then regs else regupd regs rd (load_result (amo_msize wd) true bs))
                   (v_addi pc 4)
                   (wbytes mem (getr regs rs1) (amo_store_bytes op wd bs (getr regs rs2)))
                   rom (resv_inval_w rv (getr regs rs1))).
Proof.
  ltac2:(KReplay.run1z (kr_t_SymStepR ()) [] "#+93p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g0000S10g000PO1g001Og002;S11g002YS12g003>S13g003cS14O1O1O1S15g004HS16Q11Q13!s%4!sO$S17O1S18!s2%9!s,%:O1S1;O2S1<Q1;Q1;g004kS1=Q!ss&!sU&>O1pB1!tp$?Q1?Q1=Q1;O1S1@!sO'9O1S1AO1S1Bg01`Hg01a4S1Cg0087S1DQ1D!sQ$5O1S1EQ!s%&0Q1>O1S1Fg0069S1G!t$$BO1S1Hg006SS1If>f<O2g007US1JQ1Bf8O2O3Q1GQ1Dg008WS1Kf9!vR$9WS1L!sB&=g00:7S1Mg00:WS1Ng00;CS1OO2S1PO1S1Qg00;aS1Rf:O1Q1JQ1Pg00<RS1SQ1NQ1Og01aaS1Tf9f8f7f6f5f4f3O7g00=^S1UQ!vr%VO4!t`+Og01bMS1Wg00FGS1XQ1:g00@[S1Yf@f5O2O2g01bmf9O1!uM$Y1S1Z!u&'Q1FO1S1[g01cYS1\fBf?Q1YfAf6!s^$e5S1]f:O1O4!u#$Ff4!v'0><S1^fCf@Q1YfBf7O2Q1]f;O1O4g00DDS1_O3g00JOS1`Q1H!sk$Bf>O2!s3$Gg00^WS1ag00__S1b!vt$`fS1cQ1b!wc%Q!sD$b0S1dQ1b!y6%ef0g00c7S1ffFg00dCS1gfEg00eJQ15Q!yz%hfDg00f<!yR&ifAg00EaS1jQ1AQ1ZO2S1kfCfBO8S1lf0O3S1m!tC'eg00f^S1n!s}$gcS1oQ1gfDQ1hfCQ1if@Q1kfBfAO8S1pO1S1qfCO3Q!sh1haS1rfEQ!sC-a!uP$eg00igS1s!sC+g00jlS1tQ!u^&g00l4S1uQ1b!ud$H8S1vg00m;S1wO1O3O2S1xg00n@S1yQ!v<-zg00oHS1{!s;/|i201xi213st'n1011200003101210000i221w!s?,21112201!s8GO2Q1t!uM$g!}-$<g01OTS1}Q15f:g017QS1~!w_$Zg0184S20O3S21O3fDg01fXS22fD!sQ$h7S23g01i[S24f=O1Q1_f7O3O3S25n0!ty$00!tM$Q1hg00?<S26fCQ1VO2S27Q1ig010PS28!zT%Df9O2S2!s'$:Q1kg0125S2;fBQ29g01k=S2<f>f=f7!sU%8O2O4O3S2=fAO8O2S2>O3i231opB0123Q1`!u\$L!s+$G!x@%O1!s-$d!s1,!s-$DQ1ef0Q!xD,Q!x?$Q1gg013SS2?Q1pO1g014RS2@!s3$S2Ag015RS2B!s6$!|B$;g016SQ1pQ!vg&UQ12!#6-%Q20O3!~G&8PS2C!sz'9OS2D!sz&EQ1qg01:NS2F!s9$O8Q1vQ!ya'!zs$PQ1eQ1Rf?O1Q1M!#4B$!u7&!uR%Mg01;LS2GQ1?O2S2HO1S2I!{4$1<5S2JfHg01=@S2KQ1jQ1:f0O2S2Lf1g01=gS2MQ2?Q1gfGQ1hfFQ1ifCQ1kfEfDO8S2NO1Q2@Q!s-%B!s-&D!s-&C!s-$O5O3Q1o!s2%3Q1MQ!t[$!tQ%>PS2OQ2H!tD%P!w=:?TS2Qf1!v@$@=S2R!s2'gS2Sf1O1!yY%ANS2T!sA&B7S2Uf1O1f0Q2FQ1gfJQ1hfIQ1ifFQ1kfHfGO8O1O8g01B`S2VQ2Hf2O2S2WO3O2i241ci252m'n20!|M'121124125Q1zQ1|i266report!}U/1126!}U%71pi281ii293isz!so&7!so'8129S2X!z2%g01CgS2Y!x9%zQ1|!|I1S2Z!}}2700!sI-101!~1&2OQ1bf0O!uC$[Q1y!vn&{!s-$i2:1r!sp%:!#3T&!t}$Q!|C%;1b!|C$;!|C$Q!#;;$Q!#;6&Q1Tf=f<f;f:!#;9$O7S2\Q!#;#$!sU$!|lA!zq&f0Q2XQ!uH7Q!u$5!t{<!~;/g01D`S2]f9!}{&!tVAaQ!{k'EHS2^!zN$aQ2IO1S2_i2<1mpB112<i2=1t!s1$=S2`Q!sP%2^Q2_f!w5$2IQ1uQ2HQ1S!{=%f0f1O4!}^/S2aQ1{!t&&bQ1y!s1&cQ2bQ2cQ2c!#=l$Q2_g01F0S2dfKf3f1g00I2S2eg01G5S2ff2g00]0S2gg01GTS2hQ2ff0Q2gQ!s1fgg00\QS2iQ!s%9gO1O1S2j!s,%k!#E0$O1S2li2>2p5i2?2p6n0112>!wq'?!s'$00Q2ki2@2p4!sE$@!sE'>!s'$00Q2ji2A2p3!sE$A!sE'@!s'$00!tM'i2B2p2!sJ$B!sJ'A!s'$00Q2gi2C2p1!sE$C!sE'B!s'$!sE&D2p0!sE$D!sE'C!s'$!sE$n!}P'!s?$D1!sM%S2mi2E1n!sD$E!}A%!zg$S2nO4!y]&2_f6!wt$G1S2o!#CT$GZS2pf3g01H9S2qf0O1O4O1f!|4$!yM-2Pg00EAS2rQ1MQ1;Q2fO2S2s!}#$;Q2ff3Q2eQ2ff4!wl$m!tX4O4Q!#4j$0O2S2tO3!z2%u!yq$b!#4F6S2vQ1D!z,%I9S2wfKf1Q2nO3!zP%!#3~0i2F2bs!}_2F0!|s$2_Q1^fLf4f2!tt&3!tt:S2x!vN10g01JAS2yf4!{>$[TS2zQ2xQ1Xf3f1O2O2O3O2Q!u?A{!t}1100i2G1ai2H1ki2I1v!tW$=00081112410!s':3112E12G12H4!s1+I12HpB012<!s+$=i2JCinterp_eff_accessesp?100012J!v1$^g01leS2|g01mCS2}f=Q1D!x;$!#4K%jQ1:!#FJ$2~g01LRS30!#A&$!#8@131O2O1g01n1S32Q2MfDQ2AfCQ2Ef@O5O1Q1CQ2^f=g01nYS33Q1AQ31Q1Bg01KES34Q1A!tK,:O1Q2~Q30fEf:!t;55g01oAS36Q1Af?!wg$NlS37!u41!sg'!t|68!#Jb$1MgS39!v&$GQ2]f;!#8F%;Q2Gf!t]$2Gg01NOS3:Q1X!#?Y&3;!s3%!t=,;!t=+Ff;!t=3O2O!v0$FQ2@Q1gfFQ1hfEQ1ifBQ1kfDfCO8S3<O1S3=g01KmS3>Q1:fE!wF'VO2S3?O3S3@Q2DQ!sQ%AQ1iO5!s~%3=Q3@Q3AfBO5!#<V12MfE!tF$lO1S3BQ!t%%DQ!sv%CQ2D!sA&DfAO5S3E!|M2:01S3FQ2Mg01okS3G!#Lp$f;g01M<S3H!w~$:f0O3S3IQ2GQ1<Q3Ff4i2K6c_regsi2L7c_f!s1%M4c_pci2N6c_fcsri2O!sM$s!{f%400015012K12L12M12N12OS3JO5!t&,3!sQ@K!sO$;Q3Ff2!sO@L!sO$BQ3Ff1!sO@!#D5$@Q3Ff0!sO@N!wE3O1O4i2P3old!}N$PO3Q33Q1:!{b$;Q34!s2$5Q36Q1:f?f0Q38O4Q!zS3!wH$Q!wC,f0Q!v1$3KQ3LQ3MQ!tI9!tB'i2Q2wd!u1$Q!sF'!sT1fBO2!#Fn-Q!#F_8!wJ%f1f4!u~@O!sN+!wqAP!wq%f1!wpBQQ1i!wJ%f1!wIBR!xC%f1!xBBSf0fDO8Q!#Gi$!#G^<!#7s6!#D#J!#Qm0f0fDQ!#Pt5Q27!uU$:Q1kQ!#O}&!#D`%;Q1CQ1GQ1Q!#MP'!#Fb3>f0!#Fd+O7Q!#Z`0Q1W!#4[&Y!#6K$S3TO2!s~$Of1Q1VQ1UQ18O1S3U!y8-000O2Q!#Zj'[Q1\fGfDQ1Y!#59$S3VQ1]f2!#Z[,9!#Z[+Q1^fHfEQ1YfGf<O2S3WQ1]f3!sT%_!sM&!#FsDQ!#FG32a!#Eb&!#Eh2Q2dfOf3!#>^$4Q!#>x&Q2wfO!#>s=!#>m>P!#>m$xO4Q!#=V5!#=Go!#=0'S3X!#=3$Q2|Q3:!x-0Hf=O2S3YO2S3Z!x1&4Q1VQ!x%92O1Q!#<{$HQ1hfGQ1kfDO5O1S3[!#<~%4Q!#<y%YQ1BQ!#<t%YfIf>O2S3\Q!#<Q$Cf0Q37!s?%!tP$]O1S3^!#4W1?!#<+-E!s>&3:Q!#;u+YfJf?O2S3_O2O2S3`Q2MfJQ1h!#:5%I!#:5%aQ1k!#:}'!sF%aQ1kfFO5S3b!#;$4I!si,H!si&cQ1kfEO5S3d!#:p6e!#6N/?Q!#:Y+e!#52Af!#:$+e!#55Ag!#:$&e!#56Ah!#:$&e!#4dA!#5\%Q3e!#5]Aj!#8]>S3k!#9|&Y!#9|,!x\%:!x\%]!xK6!vT3f0Q!v,$3gQ3hQ3iQ!tECl!#9y;001fF!#9yH3OQ3PQ!#8b$3RQ3Sf0fHO8S3m!#7s=S3n!#7vrQ2]f>O1fHQ22fHf>Q23Q24f4O1Q1_f;O3O3!#8:56fG!#CW%oQ1iQ28fDQ!~/%pQ1kQ2;fFQ3YQ2<fBf4f;!~T%<O2S3qO4O3fE!#8l$i2R3HokpB112Ri2S5Hread!s5$Si2T3Hal!s3$Ti2U7Hdecode!s7$Uf<!#9G+>!#9G7=g020[S3r!#Y1-!#9M;29O2S3s!uK$!#8~1FfCQ3TQ1]Q3r!#8v,8O2S3t!#8y-GfDQ3V!sO/_O!#X{$OQ1Z!s+$!#8}H!#6:0f0!#5\%S3uQ3[Q3k!z06!y/~!y/0!uQ$!y0&S3v!y37!y%%!xw5Q3rf;Q!xo/S3wO3i2V1z!|k$V!vJ$!w:$HfEQ3WQ2kO4S3x!s;$!vYI!#<5&!#ef$2IQ2_!#;O+JfGQ3\!s|$!#Uj0OQ2H!#\E1!#3:@Q!#JP&Q2o!s+$pQ1AQ!#Vu&S3yO3S3z!#3^CQ2y!ta&zQ2k!zI$A!#:K&Q3yQ3^!zl$2O3!#]x-S3{O2Q2rQ!#W\,!uN'S3|!#WD$Q3{!s^$3O2!#>13!#X_1!sq4_!sq&}Q!#X,&!#Ui<!#@,+I!xW$k!#@-K!zqg3w!#bs&S3~!yU'!}U$:O2S40Q!s<&DQ1!xv$!y\K!yQ0f0!yDN>O!#>},D!#>}53\O2O2S4!#>1,c!#>g'3d!#>U4H!#>U+G!#>U$42!#A:%S43!#>U544!zk0>!zk<;!zk$45O3S46!#>M%44!#>x@47!#>x'44!#>x@48!#>x%44!#>x@49!#>x%44!#>x@4:!#>x%44!#>x@4;!|y3S4<Q2y!#4<%!||4BQ45Q37Q3qO1S4=!}+%S4>!}/24?!}/6!{[$4S4@!}/&4?!}/R3|!|v+S4A!|y>!|@p!#n,$?Q2;!#6j%!v34A!yF3:!yF%B!#Gl%Gf;O2S4CO1!vN'DO3S4E!{v$!|wA!#AV-!|]-!s2;!|u+4<f0!wX1F!wX+!wG,F!wG%S4G!sC6G!wd+!#BuJGO8S4H!sf&!twJ!~n+@!~n/F!#Jm8Kf@O2S4IO2S4JO2S4KQ2MfK!~V,J!~V&L!#Jp-!sF$!s9$fG!#9O33b!~w7M!~w0@!~w<=!xW%NO3S4!#XT%Q4M!~wBP!~w,M!~wBQ!~w'M!~wB!#XV%Q4M!~wBS!~w'M!~wBT!vI3f2!yg1U!yJ+3}!yJ'U!yg'V!sC6V!yg'!#Yy;!#:kS!}Q$;Q26fF!#H5$4WQ1;!|c{!#:Z@!#:G+f1!z=/!s8+fE!vq20!#TZ'0!#:F%!zJ40S4X!#:C1!#9x+X!z#BY!z#,X!z#BZ!z#'X!z#B[!z#'X!z#B\!z#'X!z#B]!#Cs4!#G3%4>O3S4^!z51_!#4Y5_!z5'`!sC6`!#4v<!#4[p!#4<+f3!#4-2!s8$!#4,30!#X?&f2!#X>%!xo7a!#4;1!#3p+a!xoBb!xo,a!xoBc!xo'a!xoBd!xo'a!xoBe!xo'a!xoBf!xo7HQ3_!#<Y5DQ4N!#<D%Jf>O2S4g!#<D&O3S4h!yB1i!#445i!yB'j!sC6j!#4Qs;!y>&!#4A~!#4A30!#4A3Q26fH!#5y%k!z['S4l!sF+!s<$f1!#4P:Q3oQ1kf0!z`9m!#4Q;m!z`Bn!z`,m!z`Bo!z`'m!z`Bp!z`'m!z`Bq!z`'m!z`Br!z`4!#4D2s!#4#5s!z$'t!sC6t!#4D~Q2Gf2!#4D3Q26fJ!xr&u!xr,v!#AZ+uQ1kf3!#4S:Q26fI!sf&wQ1kf2!x|9x!#4^;x!x|By!x|,x!x|Bz!x|'x!x|B{!x|'x!x|B|!x|'x!x|B}!x|5!#3~1~!#3a5~!x|&50!sC550!#3~j!#]1:!#RC-vfHO5S5!#ef0!#]$,28f0!#c'$52Q1kQ4^!#be&fC!w9$!$9}$D!#5&~!{6$AO!#qS$Gf0Q!ze3!$E_$f2O2S53O5S54!#Q}155!zE0A!#I:;>O1O4S56O3S57!z=&55!zhA58!zh+55!zhA5!#Tb$;Q55!zhA5!#Tb$BQ55!zhA5;!zh&55!zhA5<!#<H6IQ4I!#<H5EQ56!#<H%Kf?O2S5=!#<H,5>!{H05!#U654I!#U6$5!#5:&5!#U6%S5A!sT+!sC,AO!#PmRJO8S5B!#5rYC!yb+2Q2MfM!#4~%L!#4~$5C!#5f'5D!sF+!s<&!z#$4O2S5EO5S5F!z#3G!z#0C!z#<@!z#%HO3S5!#t-&5G!z#B!$/0+5G!z#B!$/0&5G!z#B!$/0&5G!z#B!$/0&5G!z#BN!z#7KQ1YfMfBO2S5O!z06GQ5H!z0&MfAO2S5P!z0/Q!z01R!z055O!z0&S!yk'R!z0'T!z0,!sC+T!#6c|AO1fK!#3s-!#lr0>O3fKO5S5U!#6r44uQ1i!sp$@f0Q1iQ5!#mA1S5VQ1kQ5>fH!#7+%0!#>''!#7,~!#6x&2MfL!|<&K!|<&W!|<,!#QT0B!{c<?!{c%YO3fLO5S5Z!|o$!so-[!yW5JQ1YfL!y1%!#li6FQ5Y!yW&Lf@O2S5]!yW/!#C%05_!yW6!#lz%5`!y:'!#PX&5a!yW,!sC+a!#4aSKO8S5b!#4aU!#4T$N!w>&M!w>&!#iv'S5d!w>0D!w><A!w>%eO3fNO5S5f!w>$!so+!w;5LQ1YfNfCO2S5g!w;6HQ5e!w;&N!~:%h!w;/i!w;1j!w;6g!w;&k!vv'!#N4%S5l!w;,!sC+l!}lyf0fL!zv/!}g1?!ze%!}?3m!zs'i!s%$kQ5^fI!}K'g00HXS5n!}0,!t?&!#@D+!s]+!~&&S5oO2!#g%{vQ!#=L2p!#<v5p!wC'q!sC6q!{X=!#<xR5DQ!#7y2r!#7K5r!t]'s!sC6s!xzk5oO3eQ!wr6Q5U!ws=t!ws}!#F%057!#8}$u!#Fm,!~T$!xA5w!w|6w!vb'x!sC6x!xAm!#A,05IfMO5S5y!#Aq,iO5!xd4z!xG6z!u$'{!sC6{!xdltO3en0112;01!#5H$pB212!#Z<~!#Z<$@O1!#SL'4w!x>,|!#S13fJO5S5}!sO3~!#Q$@6!#Pc56!#Pc%S61!sC61O!#:jRIO8S62!#:jUQ2]fBO1Q5XQ!#=|3!#=;163!#<e463!u>'4!sC64!#8mx!w{&fJ!wd/!#8r0=O3fJ!#8r365!x%'!#3F&4hfG!#8r$e!#C>~!#C>;!#BC%JQ1;f3O2S66O5S67Q2MQ!#Bd-!s=%8!wfB9!wI69!wf':!sC6:!#3u=!#AOa!#@T%!uO$5O2S6;O5S6<!uO$!#@u,6!$$q3Q!#@416=!#?^46=!uL'>!sC6>!z4t!#?B-66!#?B2Q!#?=A53!#:H/6?!#:H|54!#9z26@!#9]46@!v]'!#UR56!#UR=!#?=SF!#9W26B!#9:46B!t]'C!sC6C!x<k6?!#?=F!ws3D!#?=~Q!#?'-53O5!x+4E!wg6E!vM'F!sC6F!x+m2MQ!#>n-5E!#>n46G!wx6!$,r%S6H!sC6H!x=lD!#>n~!#>nQJQ1;f1O2S6IO5S6J!vZ$!#>f,6I!#heB6K!#>F5K!vh'L!sC6L!xX=!#>H_67Q!#9`CM!#9C5M!t{'N!sC6N!#7:s!#=b-6I!#=b1!y-~!y-=?O!#cL%Q41Q!#wd2!y:&0O2S6O!x{3S6PQ!$H$H<O1O4S6QO3S6!$2u$<Q6P!#c,@6S!#c,'6P!#c,@6T!sO$;Q6P!#c,@6U!sO$BQ6P!#c,@6V!sO$@Q6P!#c,@6W!#X?6!$J6;6Q!$J6'S6XO3S6Y!za1Z!|A,!$J'&6Z!za'[!sC6[!|^=3m!|^Z!#p3'Q!$s{'2O2Q4JO2Q4vQ!#o~36\!#P{3!x$'\!xSB]!xS,\!xSB^!xS'\!xSB_!xS'\!xSB`!xS'\!xSBa!#Cu4!#;81b!#:s5b!w~'c!sC6c!#3as!#K''?O1fI!}M/!#K'0<O3fIO5S6d!#g`5kQ1iQ28Q6OQ3\O2S6eQ1kQ6YfF!#4R$S6feQ6fepB012:f0O1Q2]!%?m$!#KG~!#KG&4l!#3x16RfIO5!#4^,iO5S6g!wt2!|t3h!|W6h!wt'i!sC6i!|trf!|W%v!ylBj!yO6!#c`&6k!sC6k!ylyf0fIQ!yF=!#QK$!y;,!#J{9!$1k'!#Q}'!#~D%S6l!#F-~!$34,!y6&m!$0;26n!vk+!$/v'6n!w0'o!sC6o!y$=!$0;R5|!#B53p!#Ap5!#e+&6q!sC6q!xgk6l!#K6;1!x-=r!#cM~!#cM+>Q46fH!~N%!x>,!x;4!$5P56!$5P&6!$5P56!$5Pm5~!x;4u!wv6u!t]'v!sC6v!x;lr!#E+~!#E+>=!#K4$GQ1hQ4!#w9+6w!x>0=!#D`+4BO3S6xfG!#7t%!sZ+!#KG2E!v{1y!v^+!$Zt+!$hK%6z!vo'y!w4'!#g2+!sC,{!xk=!#c=9FO8S6|!#8EU!#H>&4lQ!#:BC}!#9}5}!u>'~!sC6~!#8Jx!x<&fG!w}/!#?80:O3S70!$Ji1!#8p&W!#?8%1iQ3WO2S71Q1kQ4EfD!#?8%72eQ72e!tY%301!$=M$;01!zc~!zc,!$@''C!#Fq+3;Q3ZO2S73Q6m!$EE1D!$?q6!{M,fC!$?g77!$fU0=Q6x!t[$<Q7!$f2A75!#GH'7!$f2A7!$Fa$;Q7!$f2A7!#Hm$BQ7!$f2A7!$g+$@Q7!$f2A79!}_C7:!}157!#fH%S7;!sC6;!}N=!}3`!%+O4`Q5|!#Xj0fF!xU7!$K\,E!xU9<!#Eu3!x&'<!xUB=!xU,<!xUB>!xU'<!xUB?!xU'<!xUB@!xU'<!xUBA!xU4!#4e17B!#4H47!#dX&7C!sC6C!#4e~1fGQ22fGf=Q70!${76!#4M&fC!#4L%DQ!${A$!$jv$<fAQ3rf:Q4CO4O3!#4b$S7EO3e!$f]%F!$f]$7Fg01RoS7GfFO1O6Q2y!si%4DO3S7Hg01TNS7IQ4D!s>$O3O6!#56~!#56<73!#5$'42!#Ay+3!#Wl2!#5+%7F!#5+:1S7J!#5+;J!{UBK!{U,J!{UBL!{U'J!{UBM!{U'J!{UBN!{U'J!{UB!#^13Q7H!{U1P!#4g5P!{U'Q!sC6Q!#5+y!%$t36R!%$QL6X!$v'17R!}`6!$@X&7S!sC6S!}}k!|k%!%B\%!#CQ&7Tf0!|?E!$~A8Q7TQ!$wb$!wW%!$w~G4@!%%vG!}Y/P!#J[8!%7w<7U!$xad!#49%xf1O6Q2d!vS1Vg021HS7W!s=$2kQ3WO4!veN!%Em&7VQ!%0_4I!$|~%!%0_P>O1Q!%$r4zQ47O5Q48Q49Q4:Q!$~A4!$~>?3yQ!$~6&!{-3XO!#OT37X!}9+!xz4!$}Y?1!%/T&H!w%&!%/TJ!xWm!x$J!%K:QN!%K:8N!%K:YO!%K:~!%K::7Y!tO$^Q1L!%JP%!%vB&kfCO5O1S7Z!%JH&W!%JH+3Y!y\'f0!y[$!%Da/!zl9I!zlDO!%Db,!vV01fEO2!x~o!%@R&!#@K$[Q1VO2f2O6!tL$R!s+$S!s+$T!s+$U!yX$!%ApA2gS7\!%ApA3sQ3UO!%Ae<7\O1O4Q!%A[:!sE&!%A[c!%AL%l!w'2!%AL~!%AL37\O!%AL'7]!%ALO7\!%AL27^!$q[%!%AG5lO4S7_!%AGrlO!%AGc!#x<+:!%A>+7`!%A9Pl!{0'!%O$$Q7`Q3]!#7{8a!#[:5!u@%S7!$7g&7a!#84<!%A9D!sq$c!%A9Ul!%A9~!%A93!yD+3S7d!yG&40Q!s2&!%A/~!%A/4!#5~3!y+2!%?W$7e!#6;CS7f!#>+/!y/1BQ7e!|A%2O2S7g!y23h!y26Y!x?&i!y2'h!y2R7b!%=<+7j!%=<~!xC/!%=<6!v'1A!w'3!%=<$7k!#Qf$!v@$lO3S7m!wu$!#P}x7f!%=-17!#p[+!w9,!#p[&7o!sC6!#p[m!zR+@O1Q!%;;3!vM2!%;2$7pQ4PO5Q4QQ4RQ4SQ!%8wC7!#q9+7c!u;'!#q9%S7r!sC6r!#M5k^!%8w1!%8m~!%8m0!%7]37eQ4YO5Q4ZQ4[Q4\Q!%5O=7gO3S7s!ve1t!xz6!#qB%S7u!sC6u!y?{!%4?27pQ4bO5Q4cQ4dQ4eQ!%21A!}N1D!sf$g!$ba'7v!un1w!y86!$Xp&7x!sC6x!yUt!%1{~!%1{2!%0[37eQ4nO5Q4oQ4pQ4qQ!%-M5!yB3y!x}6!#r6&7z!sC6z!yB{x!yB6yO5Q4zQ4{Q4|Q!%&m5!xp3{!xS6!#t7%S7|!sC6|!xpk!#FR:!we/]fHO5S7}!#FI:!%&c$7s!%&c~!%&cA!%&&3!#8%1!%%y$7~Q58O5Q59Q5:Q5;Q!%#fA!}}1EQ7~Q5!#VX'S8!#;-081!#?R44I!#?R$8!$Eb&8!$]l%S83!sT+!sC,3!zb=!%#=_!$~?3!v<2!$~6$84Q5JO5Q5KQ5LQ5MQ!${{:!${r%!v<1GQ84Q5P!v<,5!v<16!v<55O!v<&7!uw'6!v<'8!v<,!sC+8!{Z}!${d9!#O2&!${d&89!{i5!$S8%VQ1kQ80!${H~!${H=!${'3!xO2!$zz$8:fLO5S8;Q!$zx08<!xT5JQ5!#NG6FQ8:Q5!#NG'S8=!xT1>!xT6!#NJ%8?!x7'!$]2%S8!$Z5+!sC,@!{j>!$_uY!$z%3!v<2!$yx$8AfNO5S8BQ!$yvC!$ym%!v91HQ8AQ5h!v9,C!v91D!v96g!v9&E!ut'D!v9'!$W}+!sC,F!{gy!$y_8!{b'!$y_88GQ!$y_18=!$aCL!sX&!|<&S8HO!$yZ~!#7N2I!#6x5I!w>'J!sC6J!#7=l5DQ!#5o2K!#5A5!$XB&8L!sC6L!xuk8H!$=3:89!ws=M!$=3~!$=3+AQ7~!#6s$N!tZ'!#4]&O!xA4P!w|6!#vv&8Q!sC6Q!xAm!#<H084fMO5S8RQ!$yZ0!xd3S!xG6!#v3%S8T!sC6!%8&k8M!$aj~!$ajB!$yG37pfJO5S8U!$0<'!xT&V!#GZ@8W!vC+!#G='8W!v`'X!sC6X!xb=!$y+b!#<03!#;^2Y!#;05Y!t{'Z!sC6Z!#8:xQ!$y+<!#8?&!$y+88[!wf'!~p'7v!$y+~!$y+<!$xg$!#@S-66O5S8\!wIB]!w+6]!wI'^!sC6^!#3&=!#?pY!$xJ$!#?I-!$xJ5!#>w2_!#>I5!%=\&8`!sC6`!yRt!#>,-!$xJ$!#>,N!$sU$!#98+aO!$xJ~!#8j2b!#8M5!$_2&8c!sC6cO!#8jk5F!#8G3d!#8&5d!t]'e!sC6e!x<k8a!#>,F!ws3f!#>,~Q!#=s-53O5!x+4g!wg6g!vM'h!sC6h!x+m2MQ!#=^-5E!#=^5i!wx6!%kG&8j!sC6!%kGk8f!#=^~!#=^B!$x,$!#=L-!$x,5!#=I2k!#=+5!$bB%S8l!sC6l!x;=!$x,b!#8~Cm!#8a5m!t{'n!sC6n!#6ut!#<c,!$x,$!#<c,!xi~!xi=?O1Q!$wN3!#SU1!$wE$8oQ6SO5Q6TQ6UQ6VQ!$u2A!#~/28o!#~/'S8pO3S8q!wf1!#pf,!#<|&8!%H&&8s!sC6s!yc=!$u2_!$t^37~Q6]O5Q6^Q6_Q6`Q!$rP5!#5>2t!#4y5!#ob&8u!sC6u!z+t1!$rPA!#DO&!$rP&8v!#^L5k!zj$eQ1kQ8q!$rE'8weQ8w!$rE~!$rEO8o!$rE58x!wi3!z/2y!yj6!#n1&8z!sC6z!z/r!$rE$8O!yaB{!yD6!#mc&8|!sC6!#mcyf0fIQ!y;=!#VV%q!$rER!#m~&S8}!#@%|6m!#sx28!$dS+!#s['8!%uI&90!sC590!xm=!$r2U!#<:191!#;u49!#ms&92!sC62!xTk8}!#Dv:7}!ws<93!#[}~!#[}+>Q7e!$r25!x;294!wv6!%N#%S95!sC65!x;m8V!x;46!wv6!#or&97!sC67!x;k93!$r2~!$r2B!$qw37k!$qiC7m!vZ1!#s1+!$qi/lO4S99!vN'!#sB%S9!$g^+!sC,!%O$=!$qNb!#9KB9;!#9-49!$hy%S9<!sC6<!#7SxQ!$qN<!#>6&:O3S9=!$qN>!$qC$7m!$qC'9>eQ9>!$qC~!$qC>!$p537kQ75O5Q76Q77Q78Q!$n#5!yu3?!yG6!%~5&9@!sC6@!ydz!$l|38oQ7=O5Q7>Q7?Q7@Q!$jn5!z,3A!yh6!%Qb%S9B!sC6B!z,~!z,$!$jn%9=!$jn<!$jd57\!$jd29CO3eQ7FQ!$jR37lO3S9DQ7IQ7l!$jM~!$jM4!$iI37kQ7KO5Q7LQ7MQ7NQ!$g;59D!wz1E!y{6!%Qu&9F!sC6F!z@z!$Nh38o!$NSL8p!$H&19G!z,6!%RU&9H!sC6!%RUk!yB%!$g;,lO4S9I!$g;]9IQ!$Ia$!wW%!$I}Hi!$OxF!$Z|f!|&&_!$fU2!um$JQ!$fP&l!$fPZ9JQ!$fP<!$UhP!$Ob77`!$fPP!$OJ3`!$OJ'!zC3!#|l+!#Cr+K!|N+!x74!$Nm?1!$fP0l!$fP~!$fP3!{:&!x$I!$ce-!$cO%:Q3WQ!'%2+Y!v['f0!vZ$!$cOCf0!$cN~!$cNJ!u|&WQ7[Q3U!$cC@n0112G!#Ft&f3f2f1!$Q2$!vcI!$j5QJ!$j58J!$j5YK!$j5~!$j59!yK&2|Q2}f<Q1!'H|&8!'H|'Cf8!'J;39L!'67,C!'I&%CQ1hfBQ1if?Q1kfAf@O8S9MO1S9NfBQ2DQ!s3%Of?!'L\,<!$k:%9L!$k:,1!$k:%>!'6S%!td5D!td7P!$gy$!{=-:O!%$o,@!s>&!&vo/5O!'KA%EQ3BQ3CQ3D!#Pn$3E!#4=2!'No$!%']%CQ3?O3!'Nz%!xD2:01S9Q!|[0:!'6=+9Q!%%1@9R!%%1'9Q!%%1@9!#6k$;Q9Q!%%1@9!%]W$BQ9Q!%%1@9!%]W$@Q9Q!%%1@9V!~j?!#4-%9L!#4-,!xC%:!xC$9P!wo6!vQ3f0Q!v&$9SQ9TQ9UQ!tBA!t|$!'I2:AO!'67[C!'G%~!'G%3Q!'TH$fCQ22fCf9!'61%<O1Q1_f6!#B%$W!{`1Q!&;x$B!&;x$9XQ!%3x$?Q1Y!}u%S9YO2S9Z!#HC%AQ9YQ2<f=f<f6!sK%7!'q&%9[f@!$+1&!'sE$9Q21O3S9\g01P!tj$!#?5L2JfDQ2KQ3?Q2\Q!'n;$9MO1Q9NQ2B!s1&OQ2C!s1$!'mq&!#3,$]!'mt0!'N+;Qf1O1Q!'m[$Q!'mV'Q!'mQ$Q!'mL-3<O1!x:~!x:69\fCQ!wt7!wj%!wW%!w9'S9^!w<$Rf>O1f!#L>E!'s7,>O1Q!'s73!wJ+GQ2KQ2Lf1!wI&3<O1Q3=Q2B!s1&AQ2C!v=%!wI&!s2$!wFs1g!&rv$HQ1ifEQ1kfGfF!'ql$!w[X!sT&!'q7/!w?$eQ2Y!v1%!sa$!#<o>!'nbM!we&K!we$!#Gz2!+%e$ffDQ9Mf>O3O2!sV$S9_eQ9_eQ1IfDfBO2f5!s_8!+$?%!sM$g01]1!{k&`O2Q1ffEQ1pf0O3S9a!sR-nfDQ9]Q9`O3Q!s?0r!s?2a!t2$eQ1s!s?-1x!vx50!+#q%!vC2!+#lL!vB&!uV+g01]nS9b!v6$!sF6Q9b!ug$^jS9cfCfBfAf@f?O5!#RH%bQ9c!|Z&!#4<&!+$V&Q20g023T!s4%O2dO3O3!|}79X!|q$Q9ZO5O2O3e!#Dl:i2W6Hecall!s6$Wi2X6Hfetch!s6$X!s+$Fi2Y3rs2!s3$Yi2Z3rs1!s3$Zi2[2r!'][$[i2\2r!sn%\i2]2aq!s2$]!s+$Qi2^2op!s2$^!s+$2i2_2rv!s2$_i2`3rom!s3$`i2a3me!s3%ai2b2pc!s2$bi2c4regs!s4$ci2d4s!s4'do").
Qed.
