(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/bzip2/bzip2_compress_target/proofs/lib/K/AS/SymStepR.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import PropExec CatExec SeqExec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_SymStepR () := KReplay.lz_vm "##oGI47Corelib4Init9Datatypes4list00I4ELinuxProcessSemantics?!s<2<MemImageType7Segment00C!se:5Riscv7Prelude5bvmapK!tY+7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00!vY<6option!v[=!ut%5Instr5amoop!sRI6awidth!tI>4bool!sF45Logic2eq!wW=!x>3>!tE$!sE+:fetch_wordK!umC1!t2Z8is_ecallK!uTA2!ut=prod!w=Jinstr!vH/!z34Z!z}DDecodeC:d!s-$_anyK!tiA1K!tiMF!{v>Z02C56Stdlib6ZArith6BinInt1Z6moduloC!{#@;bv_unsignedC99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit2AS8PropExec4getr!vVA3Sem9amo_bytes!u]@1!tkq3rdn!sxiSymStepR:amo_n!u?$!{][store_ok!{]B1C!~378eq_ind_rI!tLY>machine_resul!#8?M!sn2=!sn'state!#3n[Bdrop_access_report!t_[!sk0!t_\D!~:&exec!tf&esK!vBh1!#;cH;bvmap_empty!#6zC2!~UA7Z_to_bv!v'Z=!#8T+_o!sk[6ms_mem!sdZ>!tQ%tail_any!u?afailureK!|Ii1K!zhh1!~f=list!#<M[=memory!{'&!ujj2!snj3!{rI6bv_eqbK!#B{C!vc3!#6'$4True!#9Jr6regupd!#9Mp;load!v;&!t$q9amo_msize!u}rv_addi!t{q<resv_inval_w!t%h7Cat!t}$w!#=J$!t}p?amo_!#=e$!#>P^7ms_reg!#?7[ms_f!sf^9ms_pc_val!#80]reg!ut`sv!se^fcsr!u2_om!#Ja@3Sem4cor!#@v\Cinterp_eff!#?<'C!tBEexecK!tiJ!#8vZ<!#:,%value!tbE6c!zj@!sO,7c!zTA!u6/_pc!tHJ!y>=!sO0!y$^?!wf&d_rang!wmC!#Oz&Bis_defined_illeg!|\=!tw,5is_x0!z:E3eff!z9\=ov_read!#4Q$!#R^=N!#Vf=3nat00K!sE@1!t&=!#Y_+!sjB!#FNA:bv_extract!#\+?!{rL6BvBase@l!#7h%_to!#XC@!#Br$2!wRZ@!yi$_meets_vva!zb[<write_to!#H$N!ub&=Z_to_!ug'C!u_<negb!{%E;amo_al!#VW$!~rEreg_getK!{YI6!sNJ7!sNJ8!tpFamo!#;Q>!}s-low32!tHJ1!#Z];3eqb!{[A6bv_ad!v|B!#GX&9!#PL$set!sVI4sext!#]<F!#bj&!#H882eq!#H6sb_npc4!#D4oC!|F/_!#DAn!u++ov_rdn!vpO2!tPq=!#MJ$0_is_x!#9'Z5ms!#=&=!scB4step!#H8p5mkstR!|6A4BvWf".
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
  intros segs regs pc mem rom rv w sz rs1 rs2 imm Hfetch Hecall Hdecode Hok.
  assert (Hsb : forall u : word,
    Z_to_le_bytes 1%nat (bv_unsigned (bv_extract 0 8 u)) = word_to_le_bytes 1 u).
  { intro u. unfold word_to_le_bytes. cbn [Z_to_le_bytes].
    f_equal. apply bv_eq.
    rewrite !Z_to_bv_unsigned, bv_extract_unsigned, Z.shiftr_0_r.
    apply bv_wrap_bv_wrap. lia. }
  stepR_pipeline Hfetch Hecall Hdecode.
  unfold getr; rewrite ?bv_eqb0_is_x0.
  unfold getr in Hok; rewrite ?bv_eqb0_is_x0 in Hok.
  rewrite !b_addsext.
  destruct sz; cbn [msize_bytes] in Hok |- *; cbv beta iota delta [store_val];
    rewrite Hok; cbv beta iota;
    rewrite write_to_mem_wbytes, ?Hsb, ?store_bytes_low16, ?store_bytes_low32, b_npc4;
    (destruct rv as [r|]; cbv beta iota; [|reflexivity]);
    unfold resv_inval_w;
    match goal with |- context [Z.eqb ?x ?y] => destruct (Z.eqb x y); cbv beta iota; reflexivity end.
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
  ltac2:(KReplay.run1z (kr_t_SymStepR ()) [] "#+93p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2g0000S10g000PO1g001Og002;S11g002YS12g003>S13g003cS14O1O1O1S15g004HS16Q11Q13!s%4!sO$S17O1S18!s2%9!s,%:O1S1;O2S1<Q1;Q1;g004kS1=Q!ss&!sU&>O1pB1!tp$?Q1?Q1=Q1;O1S1@!sO'9O1S1AO1S1Bg005Mg0069S1Cg006fS1DQ1D!sQ$5O1S1EQ!s%&0Q1>O1S1Fg007FS1G!t$$BO1S1Hg007`S1If>f<O2g008bS1JQ1Bf8O2O3Q1GQ1Dg009DS1Kf9!vR$:DS1L!sB&=g00:dS1Mg00;DS1Ng00<0S1OO2S1PO1S1Qg00<NS1Rf:O1Q1JQ1Pg00=?S1SQ1NQ!wG$=_S1Tf9f8f7f6f5f4f3O7g00>KS1UQ!vr%VO4!t`+Og00>iS1Wg00?IS1XQ1:g00@3S1Yf@f5O2!uB$AFf9O1!s1$B2S1Z!u&'Q1FO1S1[g00BPS1\fBf?Q1YfAf6!sS$CbS1]f:O1O4!u#$Ff4!v'0E;S1^fCf@Q1YfBf7O2Q1]f;O1O4g00F;S1_O3g00F[S1`Q1H!sk$Bf>O2!s3$Gg00G9S1ag00HAS1b!vt$IHS1cQ1b!wc%Q!sD$JRS1dQ1b!y6%ef0g00KYS1ffFg00LeS1gfEg00MlQ15Q!yz%hfDg00N^!yR&ifAg00O@S1jQ1AQ1ZO2S1kfCfBO8S1lf0O3S1m!tC'eg00OfS1n!s}$PkS1oQ1gfDQ1hfCQ1if@Q1kfBfAO8S1pO1S1qfCO3Q!sh1QiS1rfEQ!sC-a!uP$eg00RoS1s!sC+g00T4S1tQ!u^&g00U<S1uQ1b!ud$VCS1vg00VcS1wO1O3O2S1xg00WhS1yQ!v<-zg00Y0S1{!s;/|i201xi213st'n1011200003101210000i221w!s?,21112201!s8GO2Q1t!uM$g!}-$<g00Z8S1}Q15f:g00ZeS1~!w_$Zg00[HS20O3S21O3!wi$[dS22fD!sQ$]9S23g00^SS24f=O1Q1_f7O3O3S25n0!ty$00!tM$Q1hg00_kS26fCQ1VO2S27Q1ig00a@S28!zT%Df9O2S2!s'$:Q1kg00b[S2;fBQ29g00coS2<f>f=f7!sU%8O2O4O3S2=fAO8O2S2>O3i231opB0123Q1`!u\$L!s+$G!x@%O1!s-$d!s1,!s-$DQ1ef0Q!xD,Q!x?$Q1gg00eMS2?Q1p!xZ$fLS2@!s3$S2Ag00gLS2B!s6$!|B$;g00hMQ1pQ!vg&UQ12!#6-%Q20O3!~G&iKS2C!sz'jJS2D!sz&EQ1qg00kIS2F!s9$O8Q1vQ!ya'!zs$PQ1eQ1Rf?O1Q1M!#4B$!u7&!uR%Mg00lGS2GQ1?O2S2HO1S2I!{4%m0S2JfHg00n;S2KQ1jQ1:f0O2S2Lf1g00nbS2MQ2?Q1gfGQ1hfFQ1ifCQ1kfEfDO8S2NO1Q2@Q!s-%B!s-&D!s-&C!s-$O5O3Q1o!s2%3Q1MQ!t[$!tQ%oKS2OQ2H!tD%P!w=910OS2Qf1O1g0118S2R!s2'bS2Sf1O1!yY$12IS2T!sA&32S2Uf1O1f0Q2FQ1gfJQ1hfIQ1ifFQ1kfHfGO8O1O8g013[S2VQ2Hf2O2S2WO3O2i241ci252m'n20!|M'121124125Q1zQ1|i266report!}U/1126!}U%71pi281ii293isz!so&7!so'8129S2X!z2%g014bS2Y!x9%zQ1|!|I1S2Z!}}2700!sI-101!~1&2OQ1bf0O!uC$[Q1y!vn&{!s-$i2:1r!sp%:!#3T&!t}$Q!|C%;1b!|C$;!|C$Q!#;;$Q!#;6&Q1Tf=f<f;f:!#;9$O7S2\Q!#;#$!sU$!|lA!zq&f0Q2XQ!uH7Q!u$5!t{<!~;/g015[S2]f9!}{&!tVAaQ!{k&16CS2^!zN$aQ2IO1S2_i2<1mpB112<i2=1t!s1$=S2`Q!sP%2^Q2_f!w5$2IQ1uQ2HQ1S!{=%f0f1O4!}^/S2aQ1{!t&&bQ1y!s1&cQ2bQ2cQ2c!#=l$Q2_g016kS2dfKf3f1g0180S2eg018NS2ff2g018mS2gg019LS2hQ2ff0Q2gQ!s1fgg01:1S2iQ!s%9gO1O1S2j!s,%k!#E0$O1S2li2>2p5i2?2p6n0112>!wq'?!s'$00Q2ki2@2p4!sE$@!sE'>!s'$00Q2ji2A2p3!sE$A!sE'@!s'$00!tM'i2B2p2!sJ$B!sJ'A!s'$00Q2gi2C2p1!sE$C!sE'B!s'$!sE&D2p0!sE$D!sE'C!s'$!sE$n!}P'!s?$D1!sM%S2mi2E1n!sD$E!}A%!zg$S2nO4!y]&2_f6!wt$:PS2oQ1:g01;9S2pf3g01;WS2qf0O1O4O1f!|4$!yM-2Pg01<WS2rQ1MQ1;Q2fO2S2s!}#$;Q2ff3Q2eQ2ff4!wl$m!tX4O4Q!#4j$0O2S2tO3!z2%u!yq$b!#4F6S2vQ1D!z,%=7S2wfKf1Q2nO3!zP%!#3~0i2F2bs!}_2F0!|s$2_Q1^fLf4f2!tt&3!tt:S2x!vN10g01>?S2yf4!{>$?CS2zQ2xQ1Xf3f1O2O2O3O2Q!u?A{!t}1100i2G1ai2H1ki2I1v!tW$=00081112410!s':3112E12G12H4!s1+I12HpB012<!s+$=i2JCinterp_eff_accessesp?100012J!v1$^g01@@S2|g01@^S2}f=Q1D!x;$!#4K%jQ1:!#FJ$2~g01ALS30!#A&$!#8@131O2O1g01B6S32Q2MfDQ2AfCQ2Ef@O5O1Q1CQ2^f=g01B^S33Q1AQ31Q1Bg01CFS34Q1A!tK,:O1Q2~Q30fEf:!t;55g01CnS36Q1Af?!wg$DXS37!u41!sg'!t|68!#Jb$1E@S39!v&$GQ2]f;!#8F%;Q2Gf!t]$2Gg01EhS3:Q1X!#?Y&3;!s3%!t=,;!t=+Ff;!t=3O2O!v0$FQ2@Q1gfFQ1hfEQ1ifBQ1kfDfCO8S3<O1S3=g01FES3>Q1:fE!wF'VO2S3?O3S3@Q2DQ!sQ%AQ1iO5!s~%3=Q3@Q3AfBO5!#<V12MfE!tF$lO1S3BQ!t%%DQ!sv%CQ2D!sA&DfAO5S3E!|M2:01S3FQ2Mg01FjS3G!#Lp$f;g01GZS3H!w~$:f0O3S3IQ2GQ1<Q3Ff4i2K6c_regsi2L7c_f!s1%M4c_pci2N6c_fcsri2O!sM$s!{f%400015012K12L12M12N12OS3JO5!t&,3!sQ@K!sO$;Q3Ff2!sO@L!sO$BQ3Ff1!sO@!#D5$@Q3Ff0!sO@N!wE3O1O4i2P3old!}N$PO3Q33Q1:!{b$;Q34!s2$5Q36Q1:f?f0Q38O4Q!zS3!wH$Q!wC,f0Q!v1$3KQ3LQ3MQ!tI9!tB'i2Q2wd!u1$Q!sF'!sT1fBO2!#Fn-Q!#F_8!wJ%f1f4!u~@O!sN+!wqAP!wq%f1!wpBQQ1i!wJ%f1!wIBR!xC%f1!xBBSf0fDO8Q!#Gi$!#G^<!#7s6!#D#J!#Qm0f0fDQ!#Pt5Q27!uU$:Q1kQ!#O}&!#D`%;Q1CQ1GQ1Q!#MP'!#Fb3>f0!#Fd+O7Q!#Z`0Q1W!#4[&Y!#6K$S3TO2!s~$Of1Q1VQ1UQ18O1S3U!y8-000O2Q!#Zj'[Q1\fGfDQ1Y!#59$S3VQ1]f2!#Z[,9!#Z[+Q1^fHfEQ1YfGf<O2S3WQ1]f3!sT%_!sM&!#FsDQ!#FG32a!#Eb&!#Eh2Q2dfOf3!#>^$4Q!#>x&Q2wfO!#>s=!#>m>P!#>m$xO4Q!#=V5!#=Go!#=0'S3X!#=3$Q2|Q3:!x-0Hf=O2S3YO2S3Z!x1&4Q1VQ!x%92O1Q!#<{$HQ1hfGQ1kfDO5O1S3[!#<~%4Q!#<y%YQ1BQ!#<t%YfIf>O2S3\Q!#<Q$Cf0Q37!s?%!tP$]O1S3^!#4W1?!#<+-E!s>&3:Q!#;u+YfJf?O2S3_O2O2S3`Q2MfJQ1h!#:5%I!#:5%aQ1k!#:}'!sF%aQ1kfFO5S3b!#;$4I!si,H!si&cQ1kfEO5S3d!#:p6e!#6N/?Q!#:Y+e!#52Af!#:$+e!#55Ag!#:$&e!#56Ah!#:$&e!#4dA!#5\%Q3e!#5]Aj!#8]>S3k!#9|&Y!#9|,!x\%:!x\%]!xK6!vT3f0Q!v,$3gQ3hQ3iQ!tECl!#9y;001fF!#9yH3OQ3PQ!#8b$3RQ3Sf0fHO8S3m!#7s=S3n!#7vrQ2]f>O1fHQ22fHf>Q23Q24f4O1Q1_f;O3O3!#8:56fG!#CW%oQ1iQ28fDQ!~/%pQ1kQ2;fFQ3YQ2<fBf4f;!~T%<O2S3qO4O3fE!#8l$i2R3HokpB112Ri2S5Hread!s5$Si2T3Hal!s3$Ti2U7Hdecode!s7$Uf<!#9G+>!#9G7=g01HES3r!#Y1-!#9M;29O2S3s!uK$!#8~1FfCQ3TQ1]Q3r!#8v,8O2S3t!#8y-GfDQ3V!sO/_O!#X{$OQ1Z!s+$!#8}H!#6:0f0!#5\%S3uQ3[Q3k!z06!y/~!y/0!uQ$!y0&S3v!y37!y%%!xw5Q3rf;Q!xo/S3wO3i2V1z!|k$V!vJ$!w:$HfEQ3WQ2kO4S3x!s;$!vYI!#<5&!#ef$2IQ2_!#;O+JfGQ3\!s|$!#Uj0OQ2H!#\E1!#3:@Q!#JP&Q2o!s+$pQ1AQ!#Vu&S3yO3S3z!#3^CQ2y!ta&zQ2k!zI$A!#:K&Q3yQ3^!zl$2O3!#]x-S3{O2Q2rQ!#W\,!uN'S3|!#WD$Q3{!s^$3O2!#>13!#X_1!sq4_!sq&}Q!#X,&!#Ui<!#@,+I!xW$k!#@-K!zqg3w!#bs&S3~!yU'!}U$:O2S40Q!s<&DQ1!xv$!y\K!yQ0f0!yDN>O!#>},D!#>}53\O2O2S4!#>1,c!#>g'3d!#>U4H!#>U+G!#>U$42!#A:%S43!#>U544!zk0>!zk<;!zk$45O3S46!#>M%44!#>x@47!#>x'44!#>x@48!#>x%44!#>x@49!#>x%44!#>x@4:!#>x%44!#>x@4;!|y3S4<Q2y!#4<%!||4BQ45Q37Q3qO1S4=!}+%S4>!}/24?!}/6!{[$4S4@!}/&4?!}/R3|!|v+S4A!|y>!|@p!#n,$?Q2;!#6j%!v34A!yF3:!yF%B!#Gl%Gf;O2S4CO1!vN'DO3S4E!{v$!|wA!#AV-!|]-!s2;!|u+4<f0!wX1F!wX+!wG,F!wG%S4G!sC6G!wd+!#BuJGO8S4H!sf&!twJ!~n+@!~n/F!#Jm8Kf@O2S4IO2S4JO2S4KQ2MfK!~V,J!~V&L!#Jp-!sF$!s9$fG!#9O33b!~w7M!~w0@!~w<=!xW%NO3S4!#XT%Q4M!~wBP!~w,M!~wBQ!~w'M!~wB!#XV%Q4M!~wBS!~w'M!~wBT!vI3f2!yg1U!yJ+3}!yJ'U!yg'V!sC6V!yg'!#Yy;!#:kS!}Q$;Q26fF!#H5$4WQ1;!|c{!#:Z@!#:G+f1!z=/!s8+fE!vq20!#TZ'0!#:F%!zJ40S4X!#:C1!#9x+X!z#BY!z#,X!z#BZ!z#'X!z#B[!z#'X!z#B\!z#'X!z#B]!#Cs4!#G3%4>O3S4^!z51_!#4Y5_!z5'`!sC6`!#4v<!#4[p!#4<+f3!#4-2!s8$!#4,30!#X?&f2!#X>%!xo7a!#4;1!#3p+a!xoBb!xo,a!xoBc!xo'a!xoBd!xo'a!xoBe!xo'a!xoBf!xo7HQ3_!#<Y5DQ4N!#<D%Jf>O2S4g!#<D&O3S4h!yB1i!#445i!yB'j!sC6j!#4Qs;!y>&!#4A~!#4A30!#4A3Q26fH!#5y%k!z['S4l!sF+!s<$f1!#4P:Q3oQ1kf0!z`9m!#4Q;m!z`Bn!z`,m!z`Bo!z`'m!z`Bp!z`'m!z`Bq!z`'m!z`Br!z`4!#4D2s!#4#5s!z$'t!sC6t!#4D~Q2Gf2!#4D3Q26fJ!xr&u!xr,v!#AZ+uQ1kf3!#4S:Q26fI!sf&wQ1kf2!x|9x!#4^;x!x|By!x|,x!x|Bz!x|'x!x|B{!x|'x!x|B|!x|'x!x|B}!x|5!#3~1~!#3a5~!x|&50!sC550!#3~j!#]1:!#RC-vfHO5S5!#ef0!#]$,28f0!#c'$52Q1kQ4^!#be&fC!w9$!$9}$D!#5&~!{6$AO!#qS$Gf0Q!ze3!$E_$f2O2S53O5S54!#Q}155!zE0A!#I:;>O1O4S56O3S57!z=&55!zhA58!zh+55!zhA5!#Tb$;Q55!zhA5!#Tb$BQ55!zhA5;!zh&55!zhA5<!#<H6IQ4I!#<H5EQ56!#<H%Kf?O2S5=!#<H,5>!{H05!#U654I!#U6$5!#5:&5!#U6%S5A!sT+!sC,AO!#PmRJO8S5B!#5rYC!yb+2Q2MfM!#4~%L!#4~$5C!#5f'5D!sF+!s<&!z#$4O2S5EO5S5F!z#3G!z#0C!z#<@!z#%HO3S5!#t-&5G!z#B!$/0+5G!z#B!$/0&5G!z#B!$/0&5G!z#B!$/0&5G!z#BN!z#7KQ1YfMfBO2S5O!z06GQ5H!z0&MfAO2S5P!z0/Q!z01R!z055O!z0&S!yk'R!z0'T!z0,!sC+T!#6c|AO1fK!#3s-!#lr0>O3fKO5S5U!#6r44uQ1i!sp$@f0Q1iQ5!#mA1S5VQ1kQ5>fH!#7+%0!#>''!#7,~!#6x&2MfL!|<&K!|<&W!|<,!#QT0B!{c<?!{c%YO3fLO5S5Z!|o$!so-[!yW5JQ1YfL!y1%!#li6FQ5Y!yW&Lf@O2S5]!yW/!#C%05_!yW6!#lz%5`!y:'!#PX&5a!yW,!sC+a!#4aSKO8S5b!#4aU!#4T$N!w>&M!w>&!#iv'S5d!w>0D!w><A!w>%eO3fNO5S5f!w>$!so+!w;5LQ1YfNfCO2S5g!w;6HQ5e!w;&N!~:%h!w;/i!w;1j!w;6g!w;&k!vv'!#N4%S5l!w;,!sC+l!}lyf0fL!zv/!}g1?!ze%!}?3m!zs'i!s%$kQ5^fI!}K'g01I2S5n!}0,!t?&!#@D+!s]+!~&&S5oO2!#g%{vQ!#=L2p!#<v5p!wC'q!sC6q!{X=!#<xR5DQ!#7y2r!#7K5r!t]'s!sC6s!xzk5oO3eQ!wr6Q5U!ws=t!ws}!#F%057!#8}$u!#Fm,!~T$!xA5w!w|6w!vb'x!sC6x!xAm!#A,05IfMO5S5y!#Aq,iO5!xd4z!xG6z!u$'{!sC6{!xdltO3en0112;01!#5H$pB212!#Z<~!#Z<$@O1!#SL'4w!x>,|!#S13fJO5S5}!sO3~!#Q$@6!#Pc56!#Pc%S61!sC61O!#:jRIO8S62!#:jUQ2]fBO1Q5XQ!#=|3!#=;163!#<e463!u>'4!sC64!#8mx!w{&fJ!wd/!#8r0=O3fJ!#8r365!x%'!#3F&4hfG!#8r$e!#C>~!#C>;!#BC%JQ1;f3O2S66O5S67Q2MQ!#Bd-!s=%8!wfB9!wI69!wf':!sC6:!#3u=!#AOa!#@T%!uO$5O2S6;O5S6<!uO$!#@u,6!$$q3Q!#@416=!#?^46=!uL'>!sC6>!z4t!#?B-66!#?B2Q!#?=A53!#:H/6?!#:H|54!#9z26@!#9]46@!v]'!#UR56!#UR=!#?=SF!#9W26B!#9:46B!t]'C!sC6C!x<k6?!#?=F!ws3D!#?=~Q!#?'-53O5!x+4E!wg6E!vM'F!sC6F!x+m2MQ!#>n-5E!#>n46G!wx6!$,r%S6H!sC6H!x=lD!#>n~!#>nQJQ1;f1O2S6IO5S6J!vZ$!#>f,6I!#heB6K!#>F5K!vh'L!sC6L!xX=!#>H_67Q!#9`CM!#9C5M!t{'N!sC6N!#7:s!#=b-6I!#=b1!y-~!y-=?O!#cL%Q41Q!#wd2!y:&0O2S6O!x{3S6PQ!$H$H<O1O4S6QO3S6!$2u$<Q6P!#c,@6S!#c,'6P!#c,@6T!sO$;Q6P!#c,@6U!sO$BQ6P!#c,@6V!sO$@Q6P!#c,@6W!#X?6!$J6;6Q!$J6'S6XO3S6Y!za1Z!|A,!$J'&6Z!za'[!sC6[!|^=3m!|^Z!#p3'Q!$s{'2O2Q4JO2Q4vQ!#o~36\!#P{3!x$'\!xSB]!xS,\!xSB^!xS'\!xSB_!xS'\!xSB`!xS'\!xSBa!#Cu4!#;81b!#:s5b!w~'c!sC6c!#3as!#K''?O1fI!}M/!#K'0<O3fIO5S6d!#g`5kQ1iQ28Q6OQ3\O2S6eQ1kQ6YfF!#4R$S6feQ6fepB012:f0O1Q2]!%?m$!#KG~!#KG&4l!#3x16RfIO5!#4^,iO5S6g!wt2!|t3h!|W6h!wt'i!sC6i!|trf!|W%v!ylBj!yO6!#c`&6k!sC6k!ylyf0fIQ!yF=!#QK$!y;,!#J{9!$1k'!#Q}'!#~D%S6l!#F-~!$34,!y6&m!$0;26n!vk+!$/v'6n!w0'o!sC6o!y$=!$0;R5|!#B53p!#Ap5!#e+&6q!sC6q!xgk6l!#K6;1!x-=r!#cM~!#cM+>Q46fH!~N%!x>,!x;4!$5P56!$5P&6!$5P56!$5Pm5~!x;4u!wv6u!t]'v!sC6v!x;lr!#E+~!#E+>=!#K4$GQ1hQ4!#w9+6w!x>0=!#D`+4BO3S6xfG!#7t%!sZ+!#KG2E!v{1y!v^+!$Zt+!$hK%6z!vo'y!w4'!#g2+!sC,{!xk=!#c=9FO8S6|!#8EU!#H>&4lQ!#:BC}!#9}5}!u>'~!sC6~!#8Jx!x<&fG!w}/!#?80:O3S70!$Ji1!#8p&W!#?8%1iQ3WO2S71Q1kQ4EfD!#?8%72eQ72e!tY%301!$=M$;01!zc~!zc,!$@''C!#Fq+3;Q3ZO2S73Q6m!$EE1D!$?q6!{M,fC!$?g77!$fU0=Q6x!t[$<Q7!$f2A75!#GH'7!$f2A7!$Fa$;Q7!$f2A7!#Hm$BQ7!$f2A7!$g+$@Q7!$f2A79!}_C7:!}157!#fH%S7;!sC6;!}N=!}3`!%+O4`Q5|!#Xj0fF!xU7!$K\,E!xU9<!#Eu3!x&'<!xUB=!xU,<!xUB>!xU'<!xUB?!xU'<!xUB@!xU'<!xUBA!xU4!#4e17B!#4H47!#dX&7C!sC6C!#4e~1fGQ22fGf=Q70!${76!#4M&fC!#4L%DQ!${A$!$jv$<fAQ3rf:Q4CO4O3!#4b$S7EO3e!$f]%F!$f]$7Fg01ILS7GfFO1O6Q2y!si%4DO3S7Hg01JaS7IQ4D!s>$O3O6!#56~!#56<73!#5$'42!#Ay+3!#Wl2!#5+%7F!#5+:1S7J!#5+;J!{UBK!{U,J!{UBL!{U'J!{UBM!{U'J!{UBN!{U'J!{UB!#^13Q7H!{U1P!#4g5P!{U'Q!sC6Q!#5+y!%$t36R!%$QL6X!$v'17R!}`6!$@X&7S!sC6S!}}k!|k%!%B\%!#CQ&7Tf0!|?E!$~A8Q7TQ!$wb$!wW%!$w~G4@!%%vG!}Y/P!#J[8!%7w<7U!$xad!#49%xf1O6Q2d!vS1Vg01LBS7W!s=$2kQ3WO4!veN!%Em&7VQ!%0_4I!$|~%!%0_P>O1Q!%$r4zQ47O5Q48Q49Q4:Q!$~A4!$~>?3yQ!$~6&!{-3XO!#OT37X!}9+!xz4!$}Y?1!%/T&H!w%&!%/TJ!xWm!x$J!%K:QN!%K:8N!%K:YO!%K:~!%K::7Y!tO$^Q1L!%JP%!%vB&kfCO5O1S7Z!%JH&W!%JH+3Y!y\'f0!y[$!%Da/!zl9I!zlDO!%Db,!vV01fEO2!x~o!%@R&!#@K$[Q1VO2f2O6!tL$R!s+$S!s+$T!s+$U!yX$!%ApAMWS7\!%ApA3sQ3UO!%Ae<7\O1O4Q!%A[:!sE&!%A[c!%AL%l!w'2!%AL~!%AL37\O!%AL'7]!%ALO7\!%AL27^!$q[%!%AG5lO4S7_!%AGrlO!%AGc!#x<+:!%A>+7`!%A9Pl!{0'!%O$$Q7`Q3]!#7{8a!#[:5!u@%S7!$7g&7a!#84<!%A9D!sq$c!%A9Ul!%A9~!%A93!yD+3S7d!yG&40Q!s2&!%A/~!%A/4!#5~3!y+2!%?W$7e!#6;CS7f!#>+/!y/1BQ7e!|A%2O2S7g!y23h!y26Y!x?&i!y2'h!y2R7b!%=<+7j!%=<~!xC/!%=<6!v'1A!w'3!%=<$7k!#Qf$!v@$lO3S7m!wu$!#P}x7f!%=-17!#p[+!w9,!#p[&7o!sC6!#p[m!zR+@O1Q!%;;3!vM2!%;2$7pQ4PO5Q4QQ4RQ4SQ!%8wC7!#q9+7c!u;'!#q9%S7r!sC6r!#M5k^!%8w1!%8m~!%8m0!%7]37eQ4YO5Q4ZQ4[Q4\Q!%5O=7gO3S7s!ve1t!xz6!#qB%S7u!sC6u!y?{!%4?27pQ4bO5Q4cQ4dQ4eQ!%21A!}N1D!sf$g!$ba'7v!un1w!y86!$Xp&7x!sC6x!yUt!%1{~!%1{2!%0[37eQ4nO5Q4oQ4pQ4qQ!%-M5!yB3y!x}6!#r6&7z!sC6z!yB{x!yB6yO5Q4zQ4{Q4|Q!%&m5!xp3{!xS6!#t7%S7|!sC6|!xpk!#FR:!we/]fHO5S7}!#FI:!%&c$7s!%&c~!%&cA!%&&3!#8%1!%%y$7~Q58O5Q59Q5:Q5;Q!%#fA!}}1EQ7~Q5!#VX'S8!#;-081!#?R44I!#?R$8!$Eb&8!$]l%S83!sT+!sC,3!zb=!%#=_!$~?3!v<2!$~6$84Q5JO5Q5KQ5LQ5MQ!${{:!${r%!v<1GQ84Q5P!v<,5!v<16!v<55O!v<&7!uw'6!v<'8!v<,!sC+8!{Z}!${d9!#O2&!${d&89!{i5!$S8%VQ1kQ80!${H~!${H=!${'3!xO2!$zz$8:fLO5S8;Q!$zx08<!xT5JQ5!#NG6FQ8:Q5!#NG'S8=!xT1>!xT6!#NJ%8?!x7'!$]2%S8!$Z5+!sC,@!{j>!$_uY!$z%3!v<2!$yx$8AfNO5S8BQ!$yvC!$ym%!v91HQ8AQ5h!v9,C!v91D!v96g!v9&E!ut'D!v9'!$W}+!sC,F!{gy!$y_8!{b'!$y_88GQ!$y_18=!$aCL!sX&!|<&S8HO!$yZ~!#7N2I!#6x5I!w>'J!sC6J!#7=l5DQ!#5o2K!#5A5!$XB&8L!sC6L!xuk8H!$=3:89!ws=M!$=3~!$=3+AQ7~!#6s$N!tZ'!#4]&O!xA4P!w|6!#vv&8Q!sC6Q!xAm!#<H084fMO5S8RQ!$yZ0!xd3S!xG6!#v3%S8T!sC6!%8&k8M!$aj~!$ajB!$yG37pfJO5S8U!$0<'!xT&V!#GZ@8W!vC+!#G='8W!v`'X!sC6X!xb=!$y+b!#<03!#;^2Y!#;05Y!t{'Z!sC6Z!#8:xQ!$y+<!#8?&!$y+88[!wf'!~p'7v!$y+~!$y+<!$xg$!#@S-66O5S8\!wIB]!w+6]!wI'^!sC6^!#3&=!#?pY!$xJ$!#?I-!$xJ5!#>w2_!#>I5!%=\&8`!sC6`!yRt!#>,-!$xJ$!#>,N!$sU$!#98+aO!$xJ~!#8j2b!#8M5!$_2&8c!sC6cO!#8jk5F!#8G3d!#8&5d!t]'e!sC6e!x<k8a!#>,F!ws3f!#>,~Q!#=s-53O5!x+4g!wg6g!vM'h!sC6h!x+m2MQ!#=^-5E!#=^5i!wx6!%kG&8j!sC6!%kGk8f!#=^~!#=^B!$x,$!#=L-!$x,5!#=I2k!#=+5!$bB%S8l!sC6l!x;=!$x,b!#8~Cm!#8a5m!t{'n!sC6n!#6ut!#<c,!$x,$!#<c,!xi~!xi=?O1Q!$wN3!#SU1!$wE$8oQ6SO5Q6TQ6UQ6VQ!$u2A!#~/28o!#~/'S8pO3S8q!wf1!#pf,!#<|&8!%H&&8s!sC6s!yc=!$u2_!$t^37~Q6]O5Q6^Q6_Q6`Q!$rP5!#5>2t!#4y5!#ob&8u!sC6u!z+t1!$rPA!#DO&!$rP&8v!#^L5k!zj$eQ1kQ8q!$rE'8weQ8w!$rE~!$rEO8o!$rE58x!wi3!z/2y!yj6!#n1&8z!sC6z!z/r!$rE$8O!yaB{!yD6!#mc&8|!sC6!#mcyf0fIQ!y;=!#VV%q!$rER!#m~&S8}!#@%|6m!#sx28!$dS+!#s['8!%uI&90!sC590!xm=!$r2U!#<:191!#;u49!#ms&92!sC62!xTk8}!#Dv:7}!ws<93!#[}~!#[}+>Q7e!$r25!x;294!wv6!%N#%S95!sC65!x;m8V!x;46!wv6!#or&97!sC67!x;k93!$r2~!$r2B!$qw37k!$qiC7m!vZ1!#s1+!$qi/lO4S99!vN'!#sB%S9!$g^+!sC,!%O$=!$qNb!#9KB9;!#9-49!$hy%S9<!sC6<!#7SxQ!$qN<!#>6&:O3S9=!$qN>!$qC$7m!$qC'9>eQ9>!$qC~!$qC>!$p537kQ75O5Q76Q77Q78Q!$n#5!yu3?!yG6!%~5&9@!sC6@!ydz!$l|38oQ7=O5Q7>Q7?Q7@Q!$jn5!z,3A!yh6!%Qb%S9B!sC6B!z,~!z,$!$jn%9=!$jn<!$jd57\!$jd29CO3eQ7FQ!$jR37lO3S9DQ7IQ7l!$jM~!$jM4!$iI37kQ7KO5Q7LQ7MQ7NQ!$g;59D!wz1E!y{6!%Qu&9F!sC6F!z@z!$Nh38o!$NSL8p!$H&19G!z,6!%RU&9H!sC6!%RUk!yB%!$g;,lO4S9I!$g;]9IQ!$Ia$!wW%!$I}Hi!$OxF!$Z|f!|&&_!$fU2!um$JQ!$fP&l!$fPZ9JQ!$fP<!$UhP!$Ob77`!$fPP!$OJ3`!$OJ'!zC3!#|l+!#Cr+K!|N+!x74!$Nm?1!$fP0l!$fP~!$fP3!{:&!x$I!$ce-!$cO%:Q3WQ!'%2+Y!v['f0!vZ$!$cOCf0!$cN~!$cNJ!u|&WQ7[Q3U!$cC@n0112G!#Ft&f3f2f1!$Q2$!vcI!$j5QJ!$j58J!$j5YK!$j5~!$j59!yK&2|Q2}f<Q1!'H|&8!'H|'Cf8!'J;39L!'67,C!'I&%CQ1hfBQ1if?Q1kfAf@O8S9MO1S9NfBQ2DQ!s3%Of?!'L\,<!$k:%9L!$k:,1!$k:%>!'6S%!td5D!td7P!$gy$!{=-:O!%$o,@!s>&!&vo/5O!'KA%EQ3BQ3CQ3D!#Pn$3E!#4=2!'No$!%']%CQ3?O3!'Nz%!xD2:01S9Q!|[0:!'6=+9Q!%%1@9R!%%1'9Q!%%1@9!#6k$;Q9Q!%%1@9!%]W$BQ9Q!%%1@9!%]W$@Q9Q!%%1@9V!~j?!#4-%9L!#4-,!xC%:!xC$9P!wo6!vQ3f0Q!v&$9SQ9TQ9UQ!tBA!t|$!'I2:AO!'67[C!'G%~!'G%3Q!'TH$fCQ22fCf9!'61%<O1Q1_f6!#B%$W!{`1Q!&;x$B!&;x$9XQ!%3x$?Q1Y!}u%S9YO2S9Z!#HC%AQ9YQ2<f=f<f6!sK%7!'q&%9[f@!$+1&!'sE$9Q21O3S9\g01NDf9O1!#?5L2JfDQ2KQ3?Q2\Q!'n;$9MO1Q9NQ2B!s1&OQ2C!s1$!'mq&!#3,$]!'mt0!'N+;Qf1O1Q!'m[$Q!'mV'Q!'mQ$Q!'mL-3<O1!x:~!x:69\fCQ!wt7!wj%!wW%!w9'S9^!w<$Rf>O1f!#L>E!'s7,>O1Q!'s73!wJ+GQ2KQ2Lf1!wI&3<O1Q3=Q2B!s1&AQ2C!v=%!wI&!s2$!wFs1g!&rv$HQ1ifEQ1kfGfF!'ql$!w[X!sT&!'q7/!w?$eQ2Y!v1%!sa$!#<o>!'nbM!we&K!we$!#Gz2!+%e$ffDQ9Mf>O3O2!sV$S9_eQ9_eQ1IfDfBO2f5!s_8!+$?%!sM$g01O`!{k&`O2Q1ffEQ1pf0O3S9a!sR-nfDQ9]Q9`O3Q!s?0r!s?2a!t2$eQ1s!s?-1x!vx50!+#q%!vC2!+#lL!vB&!uV+g01P]S9b!v6$!sF6Q9b!ug$QYS9cfCfBfAf@f?O5!#RH%bQ9c!|Z&!#4<&!+$V&Q20g01Rm!s4%O2dO3O3!|}79X!|q$Q9ZO5O2O3e!#Dl:i2W6Hecall!s6$Wi2X6Hfetch!s6$X!s+$Fi2Y3rs2!s3$Yi2Z3rs1!s3$Zi2[2r!'][$[i2\2r!sn%\i2]2aq!s2$]!s+$Qi2^2op!s2$^!s+$2i2_2rv!s2$_i2`3rom!s3$`i2a3me!s3%ai2b2pc!s2$bi2c4regs!s4$ci2d4s!s4'do").
Qed.
