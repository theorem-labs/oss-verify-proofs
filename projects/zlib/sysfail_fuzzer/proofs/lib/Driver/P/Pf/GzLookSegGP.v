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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzAvailSegP GzLoadWalkKitP GzLookSegP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Notation mem := (word -> option byte) (only parsing).
#[local] Notation GZIP := GzStateS.GZIP (only parsing).
#[local] Notation COPY := GzStateS.COPY (only parsing).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge.
Definition ZSTREAM_PUB : Z := 48.

Definition PC_GLK_MAGIC : Z := (addr! (AddrPS.f_gz_look + 0x1b0)).    
Definition PC_GLK_MRESET : Z := (addr! (AddrPS.f_gz_look + 0x1f4)).   
Definition PC_GLK_MCPY : Z := (addr! (AddrPS.f_gz_look + 0x224)).     
Definition GLK_MEMCPY : Z := (addr! AddrPS.f_memcpy).

 
Lemma zle_split : forall n k z,
  Z_to_le_bytes (n + k) z = Z_to_le_bytes n z ++ Z_to_le_bytes k (Z.shiftr z (8 * Z.of_nat n)).
Proof.
  induction n as [|n IH]; intros k z.
  - cbn [Nat.add Z_to_le_bytes app]. rewrite Z.shiftr_0_r. reflexivity.
  - cbn [Nat.add Z_to_le_bytes app]. rewrite IH. rewrite Z.shiftr_shiftr by lia.
    replace (8 + 8 * Z.of_nat n) with (8 * Z.of_nat (S n)) by lia. reflexivity.
Qed.

 
Lemma le8_le4 : forall d h, le8 (wz (d mod 2^32 + h mod 2^32 * 2^32)) = le4 (wz d) ++ le4 (wz h).
Proof.
  intros d h. rewrite CellBridge.le8_Z_to_bv, !CellBridge.le4_Z_to_bv. change 8%nat with (4 + 4)%nat. rewrite zle_split. f_equal.
  - rewrite <- (Z_to_le_bytes_mod 4 _ 32) by lia. rewrite <- (Z_to_le_bytes_mod 4 d 32) by lia. f_equal.
    rewrite Z.mod_add by lia. apply Z.mod_mod. lia.
  - change (8 * Z.of_nat 4) with 32. rewrite Z.shiftr_div_pow2 by lia. rewrite Z.div_add by lia.
    rewrite (Z.div_small (d mod 2^32)) by (apply Z.mod_pos_bound; lia). rewrite Z.add_0_l.
    apply Z_to_le_bytes_mod. lia.
Qed.

Section LookG.
Variables (A lo : Z).
Variables (have pos mode fd path size want inp outp ag start eof past level strategy reset skip err msg : Z).
Variables (pa pd pad1 : list byte) (ti no ao to : Z) (zp1 zp2 : list byte).

Local Notation hd hv nxt direct jk how :=
  (glk_hd hv nxt pos mode fd path size want inp outp direct jk how ag start eof past level strategy reset skip err msg
          pa pd pad1).
Local Notation zpub ni ai := (zs_head ni ai ti no ao to zp1 zp2).

 
Definition glk_hd8 (hv nxt dj how : Z) : list cell :=
  [C4 (wz hv); CB 4 pa; C8 (wz nxt); C8 (wz pos);
   C4 (wz mode); C4 (wz fd); C8 (wz path); C4 (wz size); C4 (wz want); C8 (wz inp); C8 (wz outp);
   C8 (wz dj); C4 (wz how); C4 (wz ag);
   C8 (wz start); C4 (wz eof); C4 (wz past); C4 (wz level); C4 (wz strategy);
   C4 (wz reset); CB 4 pad1; C8 (wz skip); C4 (wz err); CB 4 pd; C8 (wz msg)].

Lemma glk_hd_to8 : forall m hv nxt direct jk how,
  rw_cells psegsS m A (hd hv nxt direct jk how) ->
  rw_cells psegsS m A (glk_hd8 hv nxt (direct mod 2^32 + jk mod 2^32 * 2^32) how).
Proof.
  intros m hv nxt direct jk how H. pose proof H as [[W _] _]. eapply pf_rw_cells_rebytes; [exact H| |].
  - unfold glk_hd in W. unfold glk_hd8. cbn [cells_wf cell_wf] in W |- *. tauto.
  - unfold glk_hd8, glk_hd. cbn [cells_bytes cbytes]. rewrite le8_le4. rewrite <- !app_assoc. reflexivity.
Qed.

Lemma glk_hd_of8 : forall m hv nxt dj d j how, dj = d + j * 2^32 -> 0 <= d < 2^32 -> 0 <= j < 2^32 ->
  rw_cells psegsS m A (glk_hd8 hv nxt dj how) ->
  rw_cells psegsS m A (hd hv nxt d j how).
Proof.
  intros m hv nxt dj d j how -> Hd Hj H. pose proof H as [[W _] _]. eapply pf_rw_cells_rebytes; [exact H| |].
  - unfold glk_hd8 in W. unfold glk_hd. cbn [cells_wf cell_wf] in W |- *. tauto.
  - unfold glk_hd8, glk_hd. cbn [cells_bytes cbytes].
    replace (d + j * 2^32) with (d mod 2^32 + j mod 2^32 * 2^32) by (rewrite !Z.mod_small by lia; reflexivity).
    rewrite le8_le4. rewrite <- !app_assoc. reflexivity.
Qed.

Hypothesis HA : 0 < A.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis Hlo : AddrPS.img_hi <= lo.



Definition glk_mg (ai : Z) (sp gp tp s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (m : mem) : machine_state -> Prop :=
  fun ms' => exists ra' t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    ms' = MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 (wz ai) a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz PC_GLK_MAGIC) fc None m (seg_rom psegsS).

 
Definition glk_call0 (ret pc a : Z) (sp gp tp s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    ms' = MS (mkR (wz ret) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) (wz a) a1 a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz pc) fc None m (seg_rom psegsS).

Ltac glkg_start W :=
  let MU := fresh "MU" in let WM := fresh "WM" in
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl W m) as MU; pose proof (wmono_refl psegsS m) as WM
  end.

 
Lemma glkg_avail_magic : forall (hv nxt direct jk how ni ai : Z)
    (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m A (hd hv nxt direct jk how) -> rw_cells psegsS m (A + 136) (zpub ni ai) ->
  1 <= ai < 2^31 -> (4 <= ai \/ ag = 0) -> - 2^31 <= ag < 2^31 ->
  mem_inv psegsS m ->
  evt psegsS (glk_mg ai sp gp tp s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GLK_AVAIL) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) (wz 0) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_AVAIL) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros GH ZP HAI Hcase Hag MI.
  unfold glk_hd in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GLK_AVAIL. do 3 zs. glk_br_false. do 2 zs. glk_br_false. do 2 zs.
  destruct (Z_lt_le_dec 3 ai) as [Hb|Hb].
  - glk_br_true. apply evt_done. unfold glk_mg. do 15 eexists. reflexivity.
  - glk_br_false. destruct Hcase as [Hc|Hc]; [lia|]. subst ag. do 2 zs. glk_br_true.
    apply evt_done. unfold glk_mg. do 15 eexists. reflexivity.
Qed.

 
Lemma glkg_avail_again : forall (hv nxt direct jk how ni ai : Z) (j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk psegsS m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (hd hv nxt direct jk how) -> rw_cells psegsS m (A + 136) (zpub ni ai) ->
  1 <= ai <= 3 -> ag <> 0 -> - 2^31 <= ag < 2^31 ->
  mem_inv psegsS m ->
  evt psegsS (glk_ret lo [] 0 (fun m' => rw_cells psegsS m' A (hd hv nxt direct jk how)
                                        /\ rw_cells psegsS m' (A + 136) (zpub ni ai))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GLK_AVAIL) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) (wz 0) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_AVAIL) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH ZP HAI Hag Hagr MI. glkg_start (@nil (Z * Z)).
  unfold glk_hd in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GLK_AVAIL. do 3 zs. glk_br_false. do 2 zs. glk_br_false. do 2 zs. glk_br_false. do 2 zs. glk_br_false.
  do 5 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. unfold glk_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
  unfold glk_hd, zs_head. split; [exact GH| exact ZP].
Qed.

 
Lemma glkg_tst_reset0 : forall (hv nxt direct how ni ai : Z) (j : list byte)
    (ra ra' sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk psegsS m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (hd hv nxt direct 0 how) -> rw_cells psegsS m (A + 136) (zpub ni ai) ->
  - 2^31 <= direct < 2^31 -> 1 <= ai < 2^31 ->
  mem_inv psegsS m ->
  evt psegsS (glk_at A lo [] PC_GLK_GRESET GLK_IRESET (fun a0 _ _ _ => a0 = wz (A + 136))
               (fun m' => rw_cells psegsS m' A (hd hv nxt direct 0 how) /\ rw_cells psegsS m' (A + 136) (zpub ni ai))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_TST) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH ZP HD HAI MI. glkg_start (@nil (Z * Z)).
  unfold glk_hd in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GLK_TST. do 4 zs.
  destruct (Z.eq_dec direct (-1)) as [Ed|Ed].
  - subst direct. glk_br_true. zs. glk_br_false. do 2 zs. glk_br_false. do 2 zs.
    apply evt_done. unfold glk_at. do 16 eexists. split; [reflexivity|].
    split; [reflexivity|]. split; [eexists; exact FR|]. split; [exact STK|].
    split; [unfold glk_hd, zs_head; split; [exact GH| exact ZP]|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - glk_br_false. zs. glk_br_true. do 2 zs. glk_br_false. do 2 zs.
    apply evt_done. unfold glk_at. do 16 eexists. split; [reflexivity|].
    split; [reflexivity|]. split; [eexists; exact FR|]. split; [exact STK|].
    split; [unfold glk_hd, zs_head; split; [exact GH| exact ZP]|].
    split; [exact MU|]. split; [exact WM| eassumption].
Qed.

 
Lemma glkg_avail2_reset : forall (ni ai : Z)
    (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m (A + 136) (zpub ni ai) -> 1 <= ai < 2^31 ->
  mem_inv psegsS m ->
  evt psegsS (glk_call0 PC_GLK_GRESET GLK_IRESET (A + 136) sp gp tp s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GLK_AVAIL2) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) (wz 0) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_AVAIL2) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros ZP HAI MI.
  unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GLK_AVAIL2. do 3 zs. glk_br_false. do 2 zs. glk_br_true. do 2 zs.
  apply evt_done. unfold glk_call0. do 14 eexists. reflexivity.
Qed.

 
Lemma glkg_gzip : forall (ni ai : Z) (b0 b1 b2 b3 : byte)
    (ra' sp gp tp t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m (A + 136) (zpub ni ai) -> 4 <= ai < 2^31 ->
  ov_read_bytes psegsS m (wa ni) 1 = Some [b0] -> ov_read_bytes psegsS m (wa (ni + 1)) 1 = Some [b1] ->
  ov_read_bytes psegsS m (wa (ni + 2)) 1 = Some [b2] -> ov_read_bytes psegsS m (wa (ni + 3)) 1 = Some [b3] ->
  bv_unsigned b0 = 31 -> bv_unsigned b1 = 139 -> bv_unsigned b2 = 8 -> bv_unsigned b3 < 32 ->
  mem_inv psegsS m ->
  evt psegsS (glk_call0 PC_GLK_MRESET GLK_IRESET (A + 136) sp gp tp s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 (wz ai) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_MAGIC) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros ZP HAI RD0 RD1 RD2 RD3 E0 E1 E2 E3 MI.
  unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GLK_MAGIC. do 3 zs. glk_br_false. do 3 zs. glk_br_false. do 3 zs. glk_br_false. do 3 zs. glk_br_false.
  do 3 zs. glk_br_false. do 2 zs.
  apply evt_done. unfold glk_call0. do 14 eexists. reflexivity.
Qed.

 
Lemma glkg_nogzip : forall (hv nxt direct jk how ni ai : Z) (b0 b1 b2 b3 : byte) (j : list byte)
    (ra ra' sp gp tp t0 t1 t2 s0 s1 a0 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk psegsS m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (hd hv nxt direct jk how) -> rw_cells psegsS m (A + 136) (zpub ni ai) ->
  1 <= ai < 2^31 ->
  (4 <= ai -> ov_read_bytes psegsS m (wa ni) 1 = Some [b0] /\ ov_read_bytes psegsS m (wa (ni + 1)) 1 = Some [b1]
              /\ ov_read_bytes psegsS m (wa (ni + 2)) 1 = Some [b2] /\ ov_read_bytes psegsS m (wa (ni + 3)) 1 = Some [b3]
              /\ ~ (bv_unsigned b0 = 31 /\ bv_unsigned b1 = 139 /\ bv_unsigned b2 = 8 /\ bv_unsigned b3 < 32)) ->
  mem_inv psegsS m ->
  evt psegsS (glk_at A lo [(A + 8, A + 16)] PC_GLK_MCPY GLK_MEMCPY
               (fun a0 a1 a2 _ => a0 = wz outp /\ a1 = wz ni /\ a2 = wz ai)
               (fun m' => rw_cells psegsS m' A (hd hv outp direct jk how) /\ rw_cells psegsS m' (A + 136) (zpub ni ai))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 (wz ai) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_MAGIC) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH ZP HAI HB MI. glkg_start [(A + 8, A + 16)].
  unfold glk_hd in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GLK_MAGIC.
  destruct (Z_lt_le_dec ai 4) as [Hs|Hb].
  - do 3 zs. glk_br_true. do 3 zs.
    apply evt_done. unfold glk_at. do 16 eexists. split; [reflexivity|].
    split; [repeat split; first [reflexivity | f_equal; apply Z.mod_small; lia]|].
    split; [eexists; exact FR|]. split; [exact STK|].
    split; [unfold glk_hd, zs_head; split; [exact GH| exact ZP]|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - destruct (HB Hb) as (RD0 & RD1 & RD2 & RD3 & NE).
    pose proof (bv_unsigned_in_range 8 b0) as R0. pose proof (bv_unsigned_in_range 8 b1) as R1.
    pose proof (bv_unsigned_in_range 8 b2) as R2. pose proof (bv_unsigned_in_range 8 b3) as R3.
    unfold bv_modulus in R0, R1, R2, R3. cbn in R0, R1, R2, R3.
    do 3 zs. glk_br_false.
    destruct (Z.eq_dec (bv_unsigned b0) 31) as [E0|N0]; [|do 3 zs; glk_br_true].
    1: destruct (Z.eq_dec (bv_unsigned b1) 139) as [E1|N1]; [|do 3 zs; glk_br_false; do 3 zs; glk_br_true].
    1: destruct (Z.eq_dec (bv_unsigned b2) 8) as [E2|N2]; [|do 3 zs; glk_br_false; do 3 zs; glk_br_false; do 3 zs; glk_br_true].
    1: assert (N3 : 32 <= bv_unsigned b3) by (destruct (Z_lt_le_dec (bv_unsigned b3) 32); [exfalso; tauto| lia]);
       do 3 zs; glk_br_false; do 3 zs; glk_br_false; do 3 zs; glk_br_false; do 3 zs; glk_br_true.
    all: do 3 zs.
    all: apply evt_done; unfold glk_at; do 16 eexists; split; [reflexivity|].
    all: split; [repeat split; first [reflexivity | f_equal; apply Z.mod_small; lia]|].
    all: split; [eexists; exact FR|]; split; [exact STK|].
    all: split; [unfold glk_hd, zs_head; split; [exact GH| exact ZP]|].
    all: split; [exact MU|]; split; [exact WM| eassumption].
Qed.

 
Lemma glkg_gzip_ret : forall (hv nxt direct jk how : Z) (j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk psegsS m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (hd hv nxt direct jk how) ->
  mem_inv psegsS m ->
  evt psegsS (glk_ret lo [(A + 64, A + 76)] 0 (fun m' => rw_cells psegsS m' A (hd hv nxt 0 0 GZIP))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GLK_MRESET) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_MRESET) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH MI. glkg_start [(A + 64, A + 76)].
  apply glk_hd_to8 in GH. unfold glk_hd8 in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GLK_MRESET, GZIP. do 4 zs. do 4 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. unfold glk_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
  eapply glk_hd_of8; [| | | unfold glk_hd8; exact GH]; lia.
Qed.

 
Lemma glkg_copy_ret : forall (hv nxt direct jk how ni ai : Z) (j : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m (bv_unsigned sp + -32) [CB 8 j; C8 s1; C8 s0; C8 ra] ->
  stk psegsS m lo (bv_unsigned sp + -32) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (hd hv nxt direct jk how) -> rw_cells psegsS m (A + 136) (zpub ni ai) ->
  0 <= ai < 2^31 ->
  mem_inv psegsS m ->
  evt psegsS (glk_ret lo [(A, A + 4); (A + 72, A + 76); (A + 144, A + 148)] 0
               (fun m' => rw_cells psegsS m' A (hd ai nxt direct jk COPY) /\ rw_cells psegsS m' (A + 136) (zpub ni 0))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GLK_MCPY) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) (wz (A + 136)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GLK_MCPY) fc None m (seg_rom psegsS)).
Proof.
  intros until m. intros FR STK LO1 SP63 GH ZP HAI MI. glkg_start [(A, A + 4); (A + 72, A + 76); (A + 144, A + 148)].
  unfold glk_hd in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GLK_MCPY, COPY. do 6 zs. do 4 zs. release_frame FR STK (bv_unsigned sp). zs.
  apply evt_done. unfold glk_ret. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
  unfold glk_hd, zs_head. split; [exact GH| exact ZP].
Qed.

End LookG.
