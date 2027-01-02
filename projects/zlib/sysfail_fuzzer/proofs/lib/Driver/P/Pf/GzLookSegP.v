(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Port Require Import RehostTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Port Require Import RehostP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
Import ZIface(Z_OK, Z_BUF_ERROR, Z_ERRNO, Z_STREAM_ERROR, Z_DATA_ERROR, Z_MEM_ERROR, Z_STREAM_END).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzAvailSegP GzLoadWalkKitP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Notation mem := (word -> option byte) (only parsing).
Definition GI_INFLATEINIT2_ : Z := (addr! AddrPS.f_inflateInit2_).
Definition GZ_OFF_STRM : Z := 136.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
#[local] Notation GZIP := GzStateS.GZIP (only parsing).
Definition A_ZVERSION_GZ : Z := AddrPS.a_gz_look_1.       

Definition GZ_LOOK : Z := (addr! AddrPS.f_gz_look).
Definition PC_GLK_TST : Z := (addr! (AddrPS.f_gz_look + 0x20)).      
Definition PC_GLK_MIN : Z := (addr! (AddrPS.f_gz_look + 0x80)).      
Definition PC_GLK_MOUT : Z := (addr! (AddrPS.f_gz_look + 0x94)).     
Definition PC_GLK_INIT : Z := (addr! (AddrPS.f_gz_look + 0xd8)).     
Definition PC_GLK_AVAIL : Z := (addr! (AddrPS.f_gz_look + 0x3c)).    
Definition PC_GLK_AVAIL2 : Z := (addr! (AddrPS.f_gz_look + 0x180)).   
Definition PC_GLK_GRESET : Z := (addr! (AddrPS.f_gz_look + 0x110)).   
Definition PC_GLK_FOUT : Z := (addr! (AddrPS.f_gz_look + 0x144)).     
Definition PC_GLK_FIN : Z := (addr! (AddrPS.f_gz_look + 0x14c)).      
Definition PC_GLK_IOUT : Z := (addr! (AddrPS.f_gz_look + 0xe4)).     
Definition PC_GLK_IIN : Z := (addr! (AddrPS.f_gz_look + 0xec)).      
Definition PC_GLK_ERR : Z := (addr! (AddrPS.f_gz_look + 0x160)).      
Definition GI_FREE : Z := (addr! AddrPS.f_free).
Definition GZ_ERROR_FN : Z := (addr! AddrPS.f_gz_error).
Definition GLK_IRESET : Z := (addr! AddrPS.f_inflateReset).      
Definition A_MSG_OOM : Z := AddrPS.a_gz_look_2.       

 
Lemma shl33_shr32 : forall w, 0 <= w < 2^30 -> Z.shiftr (Z.land (Z.shiftl w 33) 18446744073709551615) 32 = 2 * w.
Proof.
  intros w H. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.mod_small by lia. rewrite Z.shiftr_div_pow2 by lia.
  replace (w * 2 ^ 33) with (2 * w * 2 ^ 32) by lia. apply Z.div_mul. lia.
Qed.

 
 
 



Definition glk_hd (have nxt pos mode fd path size want inp outp direct jk how ag start eof past level strategy
                   reset skip err msg : Z) (pa pd pad1 : list byte) : list cell :=
  [C4 (wz have); CB 4 pa; C8 (wz nxt); C8 (wz pos);
   C4 (wz mode); C4 (wz fd); C8 (wz path); C4 (wz size); C4 (wz want); C8 (wz inp); C8 (wz outp);
   C4 (wz direct); C4 (wz jk); C4 (wz how); C4 (wz ag);
   C8 (wz start); C4 (wz eof); C4 (wz past); C4 (wz level); C4 (wz strategy);
   C4 (wz reset); CB 4 pad1; C8 (wz skip); C4 (wz err); CB 4 pd; C8 (wz msg)].

Lemma glk_hd_size : forall have nxt pos mode fd path size want inp outp direct jk how ag start eof past level
                           strategy reset skip err msg pa pd pad1,
  length pa = 4%nat -> length pd = 4%nat -> length pad1 = 4%nat ->
  cells_size (glk_hd have nxt pos mode fd path size want inp outp direct jk how ag start eof past level strategy
                     reset skip err msg pa pd pad1) = 136%nat.
Proof. intros. unfold glk_hd. cbn [cells_size csize]. lia. Qed.

 
Lemma glk_eqb_s32 : forall x y : Z, - 2^31 <= x < 2^31 -> - 2^31 <= y < 2^31 -> bv_eqb (wz x) (wz y) = (x =? y).
Proof.
  intros x y Hx Hy. unfold bv_eqb. rewrite !Z_to_bv_unsigned.
  change (bv_wrap 64 x) with (x mod 18446744073709551616). change (bv_wrap 64 y) with (y mod 18446744073709551616).
  destruct (Z.eqb_spec x y) as [->|Hne]; [apply Z.eqb_refl|].
  apply Z.eqb_neq. clear - Hx Hy Hne. lia.
Qed.

Ltac glk_br_true := rewrite ?glk_eqb_s32 by lia; br_true.
Ltac glk_br_false := rewrite ?glk_eqb_s32 by lia; br_false.

 
 
 

Section Look.
Variables (A lo : Z).
Variables (have nxt pos mode fd path want start eof past level strategy reset skip err msg ag : Z).
Variables (pa pd pad1 : list byte) (ti no ao to : Z) (zp1 zp2 : list byte).

Local Notation head size inp outp direct jk how :=
  (glk_hd have nxt pos mode fd path size want inp outp direct jk how ag start eof past level strategy reset skip err
          msg pa pd pad1).

Hypothesis HA : 0 < A.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis Hlo : AddrPS.img_hi <= lo.
Hypothesis Hwant : 0 < want < 2^30.

 
Definition glk_frame (m : mem) (sp ra s0 s1 : word) : Prop :=
  exists j, rw_cells psegsS m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra].



Definition glk_at (W : list (Z * Z)) (ret pc : Z) (args : word -> word -> word -> word -> Prop) (P : mem -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR (wz ret) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz pc) fc None m' (seg_rom psegsS)
    /\ args a0 a1 a2 a3
    /\ glk_frame m' sp ra s0 s1 /\ stk psegsS m' lo (bv_unsigned sp + -32)
    /\ P m'
    /\ munch W m m' /\ wmono psegsS m m' /\ mem_inv psegsS m'.



Definition glk_tst (W : list (Z * Z)) (P : mem -> Prop)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz PC_GLK_TST) fc None m' (seg_rom psegsS)
    /\ glk_frame m' sp ra s0 s1 /\ stk psegsS m' lo (bv_unsigned sp + -32)
    /\ P m'
    /\ munch W m m' /\ wmono psegsS m m' /\ mem_inv psegsS m'.

 
Definition glk_ret (W : list (Z * Z)) (r : Z) (P : mem -> Prop) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsS)
    /\ munch W m m' /\ wmono psegsS m m' /\ mem_inv psegsS m'
    /\ stk psegsS m' lo (bv_unsigned sp)
    /\ P m'.

Ltac glk_start W :=
  let MU := fresh "MU" in let WM := fresh "WM" in
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl W m) as MU; pose proof (wmono_refl psegsS m) as WM
  end.

Ltac glk_done :=
  apply evt_done; unfold glk_at; do 16 eexists; split; [reflexivity|];
  split; [repeat split; reflexivity|]; split; [eexists; eassumption|]; split; [eassumption|].

Ltac glk_tst_done :=
  apply evt_done; unfold glk_tst; do 17 eexists; split; [reflexivity|];
  split; [eexists; eassumption|]; split; [eassumption|].

Lemma glk_to_malloc_in : forall (inp outp direct jk how : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegsS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (head 0 inp outp direct jk how) ->
  mem_inv psegsS m ->
  evt psegsS (glk_at [(bv_unsigned sp + -32, bv_unsigned sp)] PC_GLK_MIN GI_MALLOC (fun a0 _ _ _ => a0 = wz want)
               (fun m' => rw_cells psegsS m' A (head 0 inp outp direct jk how))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_LOOK) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros STK LO1 SP63 GH MI. glk_start [(bv_unsigned sp + -32, bv_unsigned sp)].
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold GZ_LOOK. carve_frame 32%nat STK.
  do 8 zs. glk_br_true. do 2 zs.
  apply evt_done. unfold glk_at. do 16 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [eexists; exact FR|]. split; [exact STK|]. split; [unfold glk_hd; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma glk_after_malloc_in : forall (pin inp outp direct jk how : Z) (j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk psegsS m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (head 0 inp outp direct jk how) -> 0 <= pin < 2^64 ->
  mem_inv psegsS m ->
  evt psegsS (glk_at [(A, A + GZ_OFF_STRM)] PC_GLK_MOUT GI_MALLOC (fun a0 _ _ _ => a0 = wz (2 * want))
               (fun m' => rw_cells psegsS m' A (head 0 pin outp direct jk how))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GLK_MIN) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) (wz pin) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_MIN) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH HPIN MI. glk_start [(A, A + GZ_OFF_STRM)].
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo. unfold GZ_OFF_STRM in MU.
  unfold PC_GLK_MIN. do 5 zs. rewrite shl33_shr32 by lia.
  glk_done. split; [unfold glk_hd; exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma glk_after_malloc_out : forall (pin pout outp ni ai direct jk how : Z) (zm zst za zf zo : word) (zr j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk psegsS m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (head 0 pin outp direct jk how) ->
  rw_cells psegsS m (A + 136) (zs_head ni ai ti no ao to zp1 zp2) ->
  rw_cells psegsS m (A + 184) [C8 zm; C8 zst; C8 za; C8 zf; C8 zo; CB 24 zr] ->
  0 < pin < 2^64 -> 0 < pout < 2^64 ->
  mem_inv psegsS m ->
  evt psegsS (glk_at [(A, A + GZ_STATE_SIZE)] PC_GLK_INIT GI_INFLATEINIT2_
               (fun a0 a1 a2 a3 => a0 = wz (A + 136) /\ a1 = wz 31 /\ a2 = wz A_ZVERSION_GZ /\ a3 = wz 112)
               (fun m' => rw_cells psegsS m' A (head want pin pout direct jk how)
                          /\ rw_cells psegsS m' (A + 136) (zs_head 0 0 ti no ao to zp1 zp2)
                          /\ rw_cells psegsS m' (A + 184) [C8 zm; C8 zst; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 zr])
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GLK_MOUT) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) (wz pout) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_MOUT) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH ZP ZQ HPIN HPOUT MI. glk_start [(A, A + GZ_STATE_SIZE)].
  unfold glk_hd in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo, MU.
  unfold PC_GLK_MOUT. do 3 zs. glk_br_false. zs. glk_br_false. do 7 zs. do 6 zs.
  glk_done. split; [unfold glk_hd, zs_head; split; [exact GH| split; [exact ZP| exact ZQ]]|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

 
Lemma glk_after_init_ok : forall (j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk psegsS m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  mem_inv psegsS m ->
  evt psegsS (glk_tst [] (fun _ => True) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GLK_INIT) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) (wz 0) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_INIT) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros FR STK LO1 SP63 MI. glk_start (@nil (Z * Z)). unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GLK_INIT. zs. glk_br_true.
  glk_tst_done. split; [exact I|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

 
Lemma glk_nz_to_tst : forall (size inp outp direct jk how : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk psegsS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (head size inp outp direct jk how) -> 0 < size < 2^30 ->
  mem_inv psegsS m ->
  evt psegsS (glk_tst [(bv_unsigned sp + -32, bv_unsigned sp)] (fun m' => rw_cells psegsS m' A (head size inp outp direct jk how))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GZ_LOOK) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros STK LO1 SP63 GH HS MI. glk_start [(bv_unsigned sp + -32, bv_unsigned sp)].
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold GZ_LOOK. carve_frame 32%nat STK.
  do 8 zs. glk_br_false.
  apply evt_done. unfold glk_tst. do 17 eexists. split; [reflexivity|].
  split; [eexists; exact FR|]. split; [exact STK|]. split; [unfold glk_hd; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

 
Lemma glk_tst_avail : forall (size inp outp direct jk how : Z) (j : list byte)
    (ra ra' sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk psegsS m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (head size inp outp direct jk how) ->
  - 2^31 <= direct < 2^31 -> direct <> -1 -> - 2^31 <= jk < 2^31 -> jk <> 0 ->
  mem_inv psegsS m ->
  evt psegsS (glk_at [] PC_GLK_AVAIL GZ_AVAIL (fun a0 _ _ _ => a0 = wz A)
               (fun m' => rw_cells psegsS m' A (head size inp outp direct jk how))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_TST) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH HD HDn HJ HJn MI. glk_start (@nil (Z * Z)).
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GLK_TST. do 4 zs. glk_br_false. zs. glk_br_false. do 2 zs.
  glk_done. split; [unfold glk_hd; exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

 
Lemma glk_tst_reset : forall (size inp outp jk how : Z) (j : list byte)
    (ra ra' sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk psegsS m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (head size inp outp (-1) jk how) ->
  - 2^31 <= jk < 2^31 -> jk <> 0 ->
  mem_inv psegsS m ->
  evt psegsS (glk_at [] PC_GLK_GRESET GLK_IRESET (fun a0 _ _ _ => a0 = wz (A + 136))
               (fun m' => rw_cells psegsS m' A (head size inp outp (-1) jk how))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_TST) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH HJ HJn MI. glk_start (@nil (Z * Z)).
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GLK_TST. do 4 zs. glk_br_true. zs. glk_br_true. do 2 zs.
  glk_done. split; [unfold glk_hd; exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

 
Lemma glk_tst_avail2 : forall (size inp outp direct how ni : Z) (j : list byte)
    (ra ra' sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk psegsS m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (head size inp outp direct 0 how) ->
  rw_cells psegsS m (A + 136) (zs_head ni 0 ti no ao to zp1 zp2) ->
  - 2^31 <= direct < 2^31 ->
  mem_inv psegsS m ->
  evt psegsS (glk_at [] PC_GLK_AVAIL2 GZ_AVAIL (fun a0 _ _ _ => a0 = wz A)
               (fun m' => rw_cells psegsS m' A (head size inp outp direct 0 how)
                          /\ rw_cells psegsS m' (A + 136) (zs_head ni 0 ti no ao to zp1 zp2))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_TST) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH ZP HD MI. glk_start (@nil (Z * Z)).
  unfold glk_hd in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GLK_TST. do 4 zs.
  destruct (Z.eq_dec direct (-1)) as [Ed|Ed].
  - subst direct. glk_br_true. zs. glk_br_false. do 2 zs. glk_br_true. do 2 zs.
    glk_done. split; [unfold glk_hd, zs_head; split; [exact GH| exact ZP]|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - glk_br_false. zs. glk_br_true. do 2 zs. glk_br_true. do 2 zs.
    glk_done. split; [unfold glk_hd, zs_head; split; [exact GH| exact ZP]|].
    split; [exact MU|]. split; [exact WM| eassumption].
Qed.

 
Lemma glk_after_avail : forall (r ni ai : Z) (j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk psegsS m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m (A + 136) (zs_head ni ai ti no ao to zp1 zp2) ->
  ((r = 0 /\ ai = 0) \/ r = -1) ->
  mem_inv psegsS m ->
  evt psegsS (glk_ret [] r (fun m' => rw_cells psegsS m' (A + 136) (zs_head ni ai ti no ao to zp1 zp2))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GLK_AVAIL) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) (wz r) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_AVAIL) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros FR STK LO1 SP63 ZP HR MI. glk_start (@nil (Z * Z)).
  unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GLK_AVAIL. destruct HR as [(HR & HA0)|HR]; [subst r ai | subst r].
  - do 3 zs. glk_br_false. do 2 zs. glk_br_true. do 5 zs. release_frame FR STK (bv_unsigned sp). zs.
    apply evt_done. unfold glk_ret. do 15 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. unfold zs_head; exact ZP.
  - do 3 zs. glk_br_true. do 4 zs. release_frame FR STK (bv_unsigned sp). zs.
    apply evt_done. unfold glk_ret. do 15 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. unfold zs_head; exact ZP.
Qed.

 
Lemma glk_after_avail2 : forall (r ni ai : Z) (j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk psegsS m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m (A + 136) (zs_head ni ai ti no ao to zp1 zp2) ->
  ((r = 0 /\ ai = 0) \/ r = -1) ->
  mem_inv psegsS m ->
  evt psegsS (glk_ret [] r (fun m' => rw_cells psegsS m' (A + 136) (zs_head ni ai ti no ao to zp1 zp2))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GLK_AVAIL2) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) (wz r) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_AVAIL2) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros FR STK LO1 SP63 ZP HR MI. glk_start (@nil (Z * Z)).
  unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GLK_AVAIL2. destruct HR as [(HR & HA0)|HR]; [subst r ai | subst r].
  - do 3 zs. glk_br_false. do 2 zs. glk_br_false. zs. do 4 zs. release_frame FR STK (bv_unsigned sp). zs.
    apply evt_done. unfold glk_ret. do 15 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. unfold zs_head; exact ZP.
  - do 3 zs. glk_br_true. do 4 zs. release_frame FR STK (bv_unsigned sp). zs.
    apply evt_done. unfold glk_ret. do 15 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|]. unfold zs_head; exact ZP.
Qed.

 
Lemma glk_after_reset : forall (size inp outp direct jk how : Z) (j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk psegsS m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (head size inp outp direct jk how) ->
  - 2^31 <= jk < 2^31 ->
  mem_inv psegsS m ->
  evt psegsS (glk_ret [(A + 64, A + 76)] 0
               (fun m' => rw_cells psegsS m' A (head size inp outp 0 (if jk =? -1 then 0 else 1) GZIP))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GLK_GRESET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_GRESET) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH HJ MI. glk_start [(A + 64, A + 76)].
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GLK_GRESET, GZIP. do 4 zs.
  destruct (Z.eq_dec jk (-1)) as [Ej|Ej].
  - subst jk. replace (Z.land (-1) 18446744073709551615 <? 18446744073709551615) with false by reflexivity.
    cbn [Z.b2z]. do 3 zs. do 4 zs. release_frame FR STK (bv_unsigned sp). zs.
    apply evt_done. unfold glk_ret. do 15 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
    unfold glk_hd. exact GH.
  - replace (Z.land jk 18446744073709551615 <? 18446744073709551615) with true
      by (symmetry; apply Z.ltb_lt; change (Z.land jk 18446744073709551615) with (Z.land jk (Z.ones 64));
          rewrite Z.land_ones by lia; change (2 ^ 64) with 18446744073709551616; clear - HJ Ej;
          Z.div_mod_to_equations; lia).
    cbn [Z.b2z]. do 3 zs. do 4 zs. release_frame FR STK (bv_unsigned sp). zs.
    apply evt_done. unfold glk_ret. do 15 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
    replace (jk =? -1) with false by (symmetry; apply Z.eqb_neq; exact Ej).
    unfold glk_hd. exact GH.
Qed.

 
Lemma glk_fail_to_free_out : forall (pin pout outp direct jk how : Z) (j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk psegsS m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (head 0 pin outp direct jk how) ->
  0 <= pin < 2^64 -> 0 <= pout < 2^64 -> (pin = 0 \/ pout = 0) ->
  mem_inv psegsS m ->
  evt psegsS (glk_at [(A, A + GZ_OFF_STRM)] PC_GLK_FOUT GI_FREE (fun a0 _ _ _ => a0 = wz pout)
               (fun m' => rw_cells psegsS m' A (head 0 pin pout direct jk how))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GLK_MOUT) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) (wz pout) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_MOUT) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH HPIN HPOUT HNULL MI. glk_start [(A, A + GZ_OFF_STRM)].
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo. unfold GZ_OFF_STRM in MU.
  unfold PC_GLK_MOUT. destruct (Z.eq_dec pin 0) as [E|E].
  - subst pin. do 3 zs. glk_br_true. zs.
    glk_done. split; [unfold glk_hd; exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
  - assert (pout = 0) by (destruct HNULL; [contradiction| assumption]). subst pout.
    do 3 zs. glk_br_false. zs. glk_br_true. zs.
    glk_done. split; [unfold glk_hd; exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma glk_fail_to_free_in : forall (size pin pout direct jk how : Z) (j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk psegsS m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (head size pin pout direct jk how) ->
  mem_inv psegsS m ->
  evt psegsS (glk_at [] PC_GLK_FIN GI_FREE (fun a0 _ _ _ => a0 = wz pin)
               (fun m' => rw_cells psegsS m' A (head size pin pout direct jk how))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GLK_FOUT) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_FOUT) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH MI. glk_start (@nil (Z * Z)).
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GLK_FOUT. do 2 zs.
  glk_done. split; [unfold glk_hd; exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma glk_fail_to_error : forall (size pin pout direct jk how : Z) (j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk psegsS m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (head size pin pout direct jk how) ->
  mem_inv psegsS m ->
  evt psegsS (glk_at [] PC_GLK_ERR GZ_ERROR_FN (fun a0 a1 a2 _ => a0 = wz A /\ a1 = wz (-4) /\ a2 = wz A_MSG_OOM)
               (fun m' => rw_cells psegsS m' A (head size pin pout direct jk how))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GLK_FIN) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_FIN) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH MI. glk_start (@nil (Z * Z)).
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GLK_FIN. do 5 zs.
  glk_done. split; [unfold glk_hd; exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma glk_init_fail_to_free_out : forall (r pin pout direct jk how : Z) (j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk psegsS m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (head want pin pout direct jk how) ->
  r <> 0 -> - 2^31 <= r < 2^31 ->
  mem_inv psegsS m ->
  evt psegsS (glk_at [] PC_GLK_IOUT GI_FREE (fun a0 _ _ _ => a0 = wz pout)
               (fun m' => rw_cells psegsS m' A (head want pin pout direct jk how))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GLK_INIT) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) (wz r) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_INIT) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH HR HRr MI. glk_start (@nil (Z * Z)).
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GLK_INIT. zs. glk_br_false. do 2 zs.
  glk_done. split; [unfold glk_hd; exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma glk_init_fail_to_free_in : forall (pin pout direct jk how : Z) (j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk psegsS m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (head want pin pout direct jk how) ->
  mem_inv psegsS m ->
  evt psegsS (glk_at [] PC_GLK_IIN GI_FREE (fun a0 _ _ _ => a0 = wz pin)
               (fun m' => rw_cells psegsS m' A (head want pin pout direct jk how))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GLK_IOUT) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_IOUT) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH MI. glk_start (@nil (Z * Z)).
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GLK_IOUT. do 2 zs.
  glk_done. split; [unfold glk_hd; exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma glk_init_fail_to_error : forall (pin pout direct jk how : Z) (j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk psegsS m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (head want pin pout direct jk how) ->
  mem_inv psegsS m ->
  evt psegsS (glk_at [(A, A + GZ_OFF_STRM)] PC_GLK_ERR GZ_ERROR_FN
               (fun a0 a1 a2 _ => a0 = wz A /\ a1 = wz (-4) /\ a2 = wz A_MSG_OOM)
               (fun m' => rw_cells psegsS m' A (head 0 pin pout direct jk how))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GLK_IIN) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_IIN) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH MI. glk_start [(A, A + GZ_OFF_STRM)].
  unfold glk_hd in GH. unfold GZ_STATE_SIZE in HAlo. unfold GZ_OFF_STRM in MU.
  unfold PC_GLK_IIN. do 7 zs.
  glk_done. split; [unfold glk_hd; exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma glk_after_error : forall (j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk psegsS m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  mem_inv psegsS m ->
  evt psegsS (glk_ret [] (-1) (fun _ => True) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GLK_ERR) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_ERR) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros FR STK LO1 SP63 MI. glk_start (@nil (Z * Z)). unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GLK_ERR. do 5 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. unfold glk_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK| exact I].
Qed.

End Look.
