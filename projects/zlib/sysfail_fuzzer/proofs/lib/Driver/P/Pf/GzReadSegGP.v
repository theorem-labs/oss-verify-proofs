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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzReadSegP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Notation mem := (word -> option byte) (only parsing).

 
Definition pad0_ag (v : Z) (p : list byte) : list byte := firstn 8 p ++ le4 (wz v) ++ skipn 12 p.

Lemma le4_length14 : forall w : word, length (le4 w) = 4%nat.
Proof. intros w. reflexivity. Qed.

Lemma pad0_ag_parts : forall v p, (12 <= length p)%nat ->
  firstn 4 (pad0_ag v p) = firstn 4 p
  /\ firstn 4 (skipn 4 (pad0_ag v p)) = firstn 4 (skipn 4 p)
  /\ firstn 4 (skipn 8 (pad0_ag v p)) = le4 (wz v)
  /\ firstn 4 (skipn 12 (pad0_ag v p)) = firstn 4 (skipn 12 p).
Proof.
  intros v p L. unfold pad0_ag.
  assert (L8 : length (firstn 8 p) = 8%nat) by (rewrite length_firstn; lia).
  split; [| split; [| split]].
  - rewrite firstn_app, L8. replace (4 - 8)%nat with 0%nat by lia. rewrite firstn_O, app_nil_r.
    rewrite firstn_firstn. reflexivity.
  - rewrite skipn_app, L8. replace (4 - 8)%nat with 0%nat by lia. rewrite skipn_O.
    rewrite skipn_firstn_comm. replace (8 - 4)%nat with 4%nat by lia.
    rewrite firstn_app, length_firstn, length_skipn.
    replace (4 - Nat.min 4 (length p - 4))%nat with 0%nat by lia.
    rewrite firstn_O, app_nil_r, firstn_firstn. reflexivity.
  - rewrite skipn_app, L8. replace (8 - 8)%nat with 0%nat by lia. rewrite skipn_O.
    rewrite skipn_all2 by lia. cbn [app]. rewrite firstn_app, le4_length14. replace (4 - 4)%nat with 0%nat by lia.
    rewrite firstn_O, app_nil_r. apply firstn_all2. rewrite le4_length14. lia.
  - rewrite skipn_app, L8. rewrite skipn_all2 by lia. cbn [app].
    rewrite skipn_app, le4_length14. replace (12 - 8 - 4)%nat with 0%nat by lia. rewrite skipn_O.
    rewrite skipn_all2 by (rewrite le4_length14; lia). reflexivity.
Qed.

 
Lemma rw_cells_c4_cb4 : forall segs m A pre (w : word) post,
  rw_cells segs m A (pre ++ C4 w :: post) -> rw_cells segs m A (pre ++ CB 4 (le4 w) :: post).
Proof.
  intros segs m A pre w post [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf. destruct Hwf as [H1 [_ H3]].
  split; [split|].
  - apply cells_wf_app. split; [exact H1| split; [reflexivity| exact H3]].
  - rewrite cells_bytes_app in *. cbn [cells_bytes cbytes] in *. exact Hb.
  - rewrite cells_size_app in *. cbn [cells_size csize] in *. exact Hw.
Qed.

 
Lemma gz_head_pad0_len : forall segs m A have nxt pos mode fd path size want inp outp direct how start eof past level
                                strategy reset skip seek err msg pad0 pad1,
  rw_cells segs m A (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy
                             reset skip seek err msg pad0 pad1) ->
  (12 <= length pad0)%nat.
Proof.
  intros until pad1. intros [[Hwf _] _]. unfold gz_head in Hwf. cbn [cells_wf cell_wf] in Hwf.
  destruct Hwf as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  rewrite length_firstn, length_skipn in H. lia.
Qed.

 
Lemma head_again_set : forall segs m A have nxt pos mode fd path size want inp outp direct how start eof past level
                              strategy reset skip seek err msg pad0 pad1 v,
  (12 <= length pad0)%nat ->
  rw_cells segs m A
    [C4 (wz have); CB 4 (firstn 4 pad0); C8 (wz nxt); C8 (wz pos);
     C4 (wz mode); C4 (wz fd); C8 (wz path); C4 (wz size); C4 (wz want); C8 (wz inp); C8 (wz outp);
     C4 (wz direct); CB 4 (firstn 4 (skipn 4 pad0)); C4 (wz how); C4 (wz v);
     C8 (wz start); C4 (wz eof); C4 (wz past); C4 (wz level); C4 (wz strategy);
     C4 (wz reset); CB 4 pad1; C8 (wz skip); C4 (wz err); CB 4 (firstn 4 (skipn 12 pad0)); C8 (wz msg)] ->
  rw_cells segs m A (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy
                             reset skip seek err msg (pad0_ag v pad0) pad1).
Proof.
  intros until v. intros L H.
  apply (rw_cells_c4_cb4 segs m A
           [C4 (wz have); CB 4 (firstn 4 pad0); C8 (wz nxt); C8 (wz pos);
            C4 (wz mode); C4 (wz fd); C8 (wz path); C4 (wz size); C4 (wz want); C8 (wz inp); C8 (wz outp);
            C4 (wz direct); CB 4 (firstn 4 (skipn 4 pad0)); C4 (wz how)]) in H.
  destruct (pad0_ag_parts v pad0 L) as (E1 & E2 & E3 & E4).
  unfold gz_head. rewrite E1, E2, E3, E4. exact H.
Qed.

 
Lemma pad0_ag_ag : forall v w p, (12 <= length p)%nat -> pad0_ag v (pad0_ag w p) = pad0_ag v p.
Proof.
  intros v w p L. unfold pad0_ag.
  assert (L8 : length (firstn 8 p) = 8%nat) by (rewrite length_firstn; lia).
  assert (L12 : length (firstn 8 p ++ le4 (wz w)) = 12%nat) by (rewrite length_app, L8, le4_length14; reflexivity).
  f_equal.
  - rewrite firstn_app, L8. replace (8 - 8)%nat with 0%nat by lia. rewrite firstn_O, app_nil_r, firstn_firstn.
    reflexivity.
  - f_equal. rewrite app_assoc, skipn_app, L12. rewrite skipn_all2 by lia.
    replace (12 - 12)%nat with 0%nat by lia. rewrite skipn_O. reflexivity.
Qed.

 
Lemma lts0_pos : forall r, 0 < r < 2 ^ 63 -> bv_lts (Z_to_bv 64 0) (Z_to_bv 64 r) = true.
Proof.
  intros r H. rewrite bv_lts_zero_l, Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2 ^ 64).
  rewrite Z.mod_small by lia. apply andb_true_intro. split; apply Z.ltb_lt; lia.
Qed.
Lemma lts_0_m1 : bv_lts (Z_to_bv 64 0) (Z_to_bv 64 (-1)) = false.
Proof. vm_compute. reflexivity. Qed.
Lemma lts_m1_0 : bv_lts (Z_to_bv 64 (-1)) (Z_to_bv 64 0) = true.
Proof. vm_compute. reflexivity. Qed.

 
Definition GI_READ : Z := (addr! AddrPS.f_tramp_sys_read).
Definition GAV_STRERROR : Z := (addr! AddrPS.f_strerror).
Definition GAV_GZERROR : Z := (addr! AddrPS.f_gz_error).

Definition PC_GRC_LOOP : Z := (addr! (AddrPS.f_gz_read + 0x20c)).         
Definition PC_GRC_RET : Z := (addr! (AddrPS.f_gz_read + 0x230)).          
Definition PC_GRC_STRERR_RET : Z := (addr! (AddrPS.f_gz_read + 0x29c)).   
Definition PC_GRC_GZERR_RET : Z := (addr! (AddrPS.f_gz_read + 0x2ac)).    
Definition PC_GRP : Z := (addr! (AddrPS.f_gz_read + 0x180)).              

 
Ltac rgs_close f :=
  lazymatch type of f with
  | Prop => exact f
  | ?X -> _ => let x := fresh "x" in refine (forall x : X, _); rgs_close (f x)
  end.

Section ReadGS.
Variables (A lo : Z).
Variables (mode fd path size want inp outp direct how start level strategy reset seek msg : Z).
Variables (pad1 : list byte) (ni ti to : Z) (zp1 zp2 : list byte).

 
Local Notation hdp p0 have nxt pos eof past skip err :=
  (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset skip seek
           err msg p0 pad1).
Local Notation zpub ain no ao := (zs_head ni ain ti no ao to zp1 zp2).
Local Notation CTX P := (0 < A -> A + GZ_STATE_SIZE <= lo -> AddrPS.img_hi <= lo -> P).

 
 
 

Definition grmg_to_fetch_spec : Prop := CTX (
  forall (p0 : list byte) (len buf got nxt pos eof past skip err ain no ao : Z)
    (ra' sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x27 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m A (hdp p0 0 nxt pos eof past skip err) -> rw_cells psegsS m (A + 136) (zpub ain no ao) ->
  (eof = 0 \/ ain <> 0) -> (how = 0 \/ len < 2 * size) ->
  0 <= eof < 2^31 -> 0 <= ain < 2^31 -> - 2^31 <= how < 2^31 -> 0 <= size < 2^30 -> 0 < len < 2^31 ->
  evt psegsS (fun ms' => exists a1 x25 x26 x27,
               ms' = MS (mkR (wz PC_GRD_MFETCH) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz A)
                             a1 a2 a3 a4 a5 a6 a7 (wz buf) (wz got) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11)
                             x25 x26 x27 t3 t4 t5 t6)
                        F (wz GZ_FETCH) fc None m (seg_rom psegsS))
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) a0 a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz got) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11) x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_MAIN) fc None m (seg_rom psegsS))).

Definition grmg_to_gzip_spec : Prop := CTX (
  forall (p0 : list byte) (len buf got nxt pos eof past skip err ain no ao : Z)
    (ra' sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x27 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m A (hdp p0 0 nxt pos eof past skip err) -> rw_cells psegsS m (A + 136) (zpub ain no ao) ->
  (eof = 0 \/ ain <> 0) -> how <> 0 -> how <> 1 ->
  0 <= eof < 2^31 -> 0 <= ain < 2^31 -> - 2^31 <= how < 2^31 -> 0 <= size < 2^30 -> 2 * size <= len < 2^31 ->
  0 <= buf < 2^64 -> mem_inv psegsS m ->
  evt psegsS (fun ms' => exists a1 m',
               ms' = MS (mkR (wz PC_GRD_MDEC) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz A)
                             a1 a2 a3 a4 a5 a6 a7 (wz buf) (wz got) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11)
                             (wz 0) (wz len) (wz len) t3 t4 t5 t6)
                        F (wz GDC_DECOMP) fc None m' (seg_rom psegsS)
               /\ rw_cells psegsS m' A (hdp p0 0 nxt pos eof past skip err)
               /\ rw_cells psegsS m' (A + 136) (zpub ain buf len)
               /\ munch [(A + 160, A + 176)] m m' /\ wmono psegsS m m' /\ mem_inv psegsS m')
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) a0 a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz got) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11) x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_MAIN) fc None m (seg_rom psegsS))).



Definition grmg_to_copy_spec : Prop := CTX (
  forall (p0 : list byte) (len buf got nxt pos eof past skip err ain no ao : Z) (ev : word)
    (ra' sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x27 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m A (hdp p0 0 nxt pos eof past skip err) -> rw_cells psegsS m (A + 136) (zpub ain no ao) ->
  (eof = 0 \/ ain <> 0) -> how = 1 ->
  0 <= eof < 2^31 -> 0 <= ain < 2^31 -> 0 <= size < 2^30 -> 2 * size <= len < 2^31 ->
  rw_cells psegsS m (bv_unsigned tp + -164) [C4 ev] -> 164 <= bv_unsigned tp -> bv_unsigned tp + -160 <= lo ->
  (bv_unsigned tp + -160 <= A \/ A + GZ_STATE_SIZE <= bv_unsigned tp + -164) ->
  mem_inv psegsS m ->
  evt psegsS (fun ms' => exists ra'' a0' a1' m',
               ms' = MS (mkR ra'' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) a0' a1' a2 a3 a4 a5 a6 a7
                             (wz buf) (wz got) (wz (bv_unsigned tp + -164)) (wz (-1)) (wz 1) (wz 4294967295) (wz 11)
                             (wz 0) (wz len) (wz len) t3 t4 t5 t6)
                        F (wz PC_GRC_LOOP) fc None m' (seg_rom psegsS)
               /\ rw_cells psegsS m' A (hdp (pad0_ag 0 p0) 0 nxt pos eof past skip err)
               /\ rw_cells psegsS m' (bv_unsigned tp + -164) [C4 (wz 0)]
               /\ munch [(A, A + 136); (bv_unsigned tp + -164, bv_unsigned tp + -160)] m m'
               /\ wmono psegsS m m' /\ mem_inv psegsS m')
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) a0 a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz got) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11) x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_MAIN) fc None m (seg_rom psegsS))).

 
 
 

 
Definition grc_read_spec : Prop := CTX (
  forall (p0 : list byte) (len buf got h have nxt pos eof past skip err : Z) (E : word)
    (ra' sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m A (hdp p0 have nxt pos eof past skip err) -> 0 <= fd < 2^31 ->
  0 <= h < len -> len < 2^31 -> 0 <= buf -> buf + len < 2^63 ->
  evt psegsS (fun ms' => exists t0' t1' t2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
               ms' = MS (mkR (wz PC_GRC_RET) (wz (bv_unsigned sp + -112)) gp tp t0' t1' t2' (wz A) (wz len) (wz fd)
                             (wz (buf + h)) (wz (Z.min (len - h) 0x40000000)) a3' a4' a5' a6' a7'
                             (wz buf) (wz got) E (wz (-1)) (wz 1) (wz 4294967295) (wz 11) (wz h) (wz len) (wz len)
                             t3' t4' t5' t6')
                        F (wz GI_READ) fc None m (seg_rom psegsS))
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) a0 a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz got) E (wz (-1)) (wz 1) (wz 4294967295) (wz 11) (wz h) (wz len) (wz len) t3 t4 t5 t6)
        F (wz PC_GRC_LOOP) fc None m (seg_rom psegsS))).

 
Definition grc_more_spec : Prop := CTX (
  forall (len buf got h r : Z) (E : word)
    (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  0 <= h -> 0 < r -> h + r < len -> len < 2^31 ->
  evt psegsS (fun ms' => exists a1',
               ms' = MS (mkR (wz PC_GRC_RET) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz r) a1'
                             a2 a3 a4 a5 a6 a7 (wz buf) (wz got) E (wz (-1)) (wz 1) (wz 4294967295) (wz 11)
                             (wz (h + r)) (wz len) (wz len) t3 t4 t5 t6)
                        F (wz PC_GRC_LOOP) fc None m (seg_rom psegsS))
    (MS (mkR (wz PC_GRC_RET) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz r) a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz got) E (wz (-1)) (wz 1) (wz 4294967295) (wz 11) (wz h) (wz len) (wz len) t3 t4 t5 t6)
        F (wz PC_GRC_RET) fc None m (seg_rom psegsS))).

 
Definition grc_full_spec : Prop := CTX (
  forall (len buf got h r : Z) (E : word)
    (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  0 <= h -> 0 < r -> len <= h + r -> h + r <= len -> len < 2^31 ->
  evt psegsS (fun ms' => exists a1',
               ms' = MS (mkR (wz PC_GRC_RET) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz 0) a1'
                             a2 a3 a4 a5 a6 a7 (wz buf) (wz got) E (wz (-1)) (wz 1) (wz 4294967295) (wz 11)
                             (wz (h + r)) (wz len) (wz len) t3 t4 t5 t6)
                        F (wz PC_GRP) fc None m (seg_rom psegsS))
    (MS (mkR (wz PC_GRC_RET) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz r) a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz got) E (wz (-1)) (wz 1) (wz 4294967295) (wz 11) (wz h) (wz len) (wz len) t3 t4 t5 t6)
        F (wz PC_GRC_RET) fc None m (seg_rom psegsS))).

 
Definition grc_eof_spec : Prop := CTX (
  forall (p0 : list byte) (len buf got h have nxt pos eof past skip err : Z) (E : word)
    (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m A (hdp p0 have nxt pos eof past skip err) -> 0 <= h < 2^31 -> len < 2^31 -> mem_inv psegsS m ->
  evt psegsS (fun ms' => exists a1' m',
               ms' = MS (mkR (wz PC_GRC_RET) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz 0) a1'
                             a2 a3 a4 a5 a6 a7 (wz buf) (wz got) E (wz (-1)) (wz 1) (wz 4294967295) (wz 11)
                             (wz h) (wz len) (wz len) t3 t4 t5 t6)
                        F (wz PC_GRP) fc None m' (seg_rom psegsS)
               /\ rw_cells psegsS m' A (hdp p0 have nxt pos 1 past skip err)
               /\ munch [(A, A + 136)] m m' /\ wmono psegsS m m' /\ mem_inv psegsS m')
    (MS (mkR (wz PC_GRC_RET) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz 0) a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz got) E (wz (-1)) (wz 1) (wz 4294967295) (wz 11) (wz h) (wz len) (wz len) t3 t4 t5 t6)
        F (wz PC_GRC_RET) fc None m (seg_rom psegsS))).



Definition grc_err_spec : Prop := CTX (
  forall (p0 : list byte) (len buf got h e P have nxt pos eof past skip err : Z)
    (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m A (hdp (pad0_ag 0 p0) have nxt pos eof past skip err) -> (12 <= length p0)%nat ->
  rw_cells psegsS m P [C4 (wz e)] -> (P + 4 <= A \/ A + GZ_STATE_SIZE <= P) ->
  0 < e < 4096 -> (e <> 11 \/ h = 0) -> 0 <= h < 2^31 ->
  mem_inv psegsS m ->
  evt psegsS (fun ms' => exists a1' m',
               ms' = MS (mkR (wz PC_GRC_STRERR_RET) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz e)
                             a1' a2 a3 a4 a5 a6 a7 (wz buf) (wz got) (wz P) (wz (-1)) (wz 1) (wz 4294967295) (wz 11)
                             (wz h) (wz len) (wz len) t3 t4 t5 t6)
                        F (wz GAV_STRERROR) fc None m' (seg_rom psegsS)
               /\ rw_cells psegsS m' A (hdp (pad0_ag (if e =? 11 then 1 else 0) p0) have nxt pos eof past skip err)
               /\ munch [(A, A + 136)] m m' /\ wmono psegsS m m' /\ mem_inv psegsS m')
    (MS (mkR (wz PC_GRC_RET) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz (-1)) a1 a2 a3 a4 a5 a6
             a7 (wz buf) (wz got) (wz P) (wz (-1)) (wz 1) (wz 4294967295) (wz 11) (wz h) (wz len) (wz len)
             t3 t4 t5 t6)
        F (wz PC_GRC_RET) fc None m (seg_rom psegsS))).



Definition grc_err_again_spec : Prop := CTX (
  forall (p0 : list byte) (len buf got h P have nxt pos eof past skip err : Z)
    (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m A (hdp (pad0_ag 0 p0) have nxt pos eof past skip err) -> (12 <= length p0)%nat ->
  rw_cells psegsS m P [C4 (wz 11)] -> (P + 4 <= A \/ A + GZ_STATE_SIZE <= P) ->
  0 < h < 2^31 ->
  mem_inv psegsS m ->
  evt psegsS (fun ms' => exists a1' m',
               ms' = MS (mkR (wz PC_GRC_RET) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz 0)
                             a1' a2 a3 a4 a5 a6 a7 (wz buf) (wz got) (wz P) (wz (-1)) (wz 1) (wz 4294967295) (wz 11)
                             (wz h) (wz len) (wz len) t3 t4 t5 t6)
                        F (wz PC_GRP) fc None m' (seg_rom psegsS)
               /\ rw_cells psegsS m' A (hdp (pad0_ag 1 p0) have nxt pos eof past skip err)
               /\ munch [(A, A + 136)] m m' /\ wmono psegsS m m' /\ mem_inv psegsS m')
    (MS (mkR (wz PC_GRC_RET) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz (-1)) a1 a2 a3 a4 a5 a6
             a7 (wz buf) (wz got) (wz P) (wz (-1)) (wz 1) (wz 4294967295) (wz 11) (wz h) (wz len) (wz len)
             t3 t4 t5 t6)
        F (wz PC_GRC_RET) fc None m (seg_rom psegsS))).

 
Definition grc_err_strerr_spec : Prop := CTX (
  forall (M : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  evt psegsS (fun ms' => ms' = MS (mkR (wz PC_GRC_GZERR_RET) sp gp tp t0 t1 t2 s0 s1 s0 (wz (-1)) (wz M) a3 a4 a5 a6 a7
                                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                  F (wz GAV_GZERROR) fc None m (seg_rom psegsS))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz M) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRC_STRERR_RET) fc None m (seg_rom psegsS))).

 
Definition grc_err_flag_spec : Prop := CTX (
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  evt psegsS (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (-1)) a1 a2 a3 a4 a5 a6 a7
                                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                  F (wz PC_GRP) fc None m (seg_rom psegsS))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRC_GZERR_RET) fc None m (seg_rom psegsS))).

 
 
 



Definition grz_haveW_spec : Prop := CTX (
  forall (len buf got k r : Z)
    (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x20 x25 x26 x27 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m A [C4 (wz k)] -> 0 <= k < 2^31 -> mem_inv psegsS m ->
  evt psegsS (fun ms' => exists m',
               ms' = MS (mkR (wz PC_GRD_MDEC) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz r) a1
                             a2 a3 a4 a5 a6 a7 (wz buf) (wz got) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11)
                             (wz k) x26 x27 t3 t4 t5 t6)
                        F (wz PC_GRP) fc None m' (seg_rom psegsS)
               /\ rw_cells psegsS m' A [C4 (wz 0)]
               /\ munch [(A, A + 4)] m m' /\ wmono psegsS m m' /\ mem_inv psegsS m')
    (MS (mkR (wz PC_GRD_MDEC) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz r) a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz got) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11) x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_MDEC) fc None m (seg_rom psegsS))).

 
 
 

 
Definition grp_more_spec : Prop := CTX (
  forall (p0 : list byte) (len buf got k have nxt pos eof past skip err : Z)
    (ra ra' sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
     x20 x26 x27 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 -> stk psegsS m lo (bv_unsigned sp + -112) ->
  lo <= bv_unsigned sp - 112 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (hdp p0 have nxt pos eof past skip err) -> 0 <= k < len -> len < 2^31 ->
  - 2^63 <= pos -> pos + k < 2^63 -> 0 <= buf -> buf + len < 2^64 -> 0 <= got < 2^31 -> mem_inv psegsS m ->
  evt psegsS (grd_main A lo (len - k) (buf + k) (got + k) [(A, A + 136)]
               (fun m' => rw_cells psegsS m' A (hdp p0 have nxt (pos + k) eof past skip err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz 0) a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz got) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11) (wz k) x26 x27 t3 t4 t5 t6)
        F (wz PC_GRP) fc None m (seg_rom psegsS))).

 
Definition grp_exit_spec : Prop := CTX (
  forall (p0 : list byte) (len buf got k f have nxt pos eof past skip err : Z)
    (ra ra' sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
     x20 x26 x27 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  grd_frame m sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 -> stk psegsS m lo (bv_unsigned sp + -112) ->
  lo <= bv_unsigned sp - 112 -> bv_unsigned sp < 2^63 ->
  rw_cells psegsS m A (hdp p0 have nxt pos eof past skip err) -> 0 <= k <= len -> len < 2^31 ->
  (len - k = 0 \/ f <> 0) -> - 2^63 <= f < 2^63 ->
  - 2^63 <= pos -> pos + k < 2^63 -> 0 <= buf -> buf + len < 2^64 -> 0 <= got < 2^31 -> mem_inv psegsS m ->
  evt psegsS (grd_exit A lo (len - k) (buf + k) (got + k) [(A, A + 136)]
               (fun m' => rw_cells psegsS m' A (hdp p0 have nxt (pos + k) eof past skip err))
               ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz f) a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz got) x20 (wz (-1)) (wz 1) (wz 4294967295) (wz 11) (wz k) x26 x27 t3 t4 t5 t6)
        F (wz PC_GRP) fc None m (seg_rom psegsS))).

 
 
 

 
Definition grsg_to_fetch_spec : Prop := CTX (
  forall (p0 : list byte) (len buf rem nxt pos eof past skip err ain no ao : Z)
    (ra' sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegsS m A (hdp p0 0 nxt pos eof past skip err) -> rw_cells psegsS m (A + 136) (zpub ain no ao) ->
  eof <> 0 -> ain <> 0 -> 0 <= eof < 2^31 -> 0 <= ain < 2^31 ->
  evt psegsS (fun ms' => exists a1,
               ms' = MS (mkR (wz PC_GRD_SFETCH) (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz A)
                             a1 a2 a3 a4 a5 a6 a7 (wz buf) (wz (-1)) x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                        F (wz GZ_FETCH) fc None m (seg_rom psegsS))
    (MS (mkR ra' (wz (bv_unsigned sp + -112)) gp tp t0 t1 t2 (wz A) (wz len) (wz rem) a1 a2 a3 a4 a5 a6 a7
             (wz buf) (wz (-1)) x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
        F (wz PC_GRD_SKIP) fc None m (seg_rom psegsS))).

End ReadGS.

 
Definition grmg_to_fetch_stmt : Prop := ltac:(rgs_close grmg_to_fetch_spec).
Definition grmg_to_gzip_stmt : Prop := ltac:(rgs_close grmg_to_gzip_spec).
Definition grmg_to_copy_stmt : Prop := ltac:(rgs_close grmg_to_copy_spec).
Definition grc_read_stmt : Prop := ltac:(rgs_close grc_read_spec).
Definition grc_more_stmt : Prop := ltac:(rgs_close grc_more_spec).
Definition grc_full_stmt : Prop := ltac:(rgs_close grc_full_spec).
Definition grc_eof_stmt : Prop := ltac:(rgs_close grc_eof_spec).
Definition grc_err_stmt : Prop := ltac:(rgs_close grc_err_spec).
Definition grc_err_again_stmt : Prop := ltac:(rgs_close grc_err_again_spec).
Definition grc_err_strerr_stmt : Prop := ltac:(rgs_close grc_err_strerr_spec).
Definition grc_err_flag_stmt : Prop := ltac:(rgs_close grc_err_flag_spec).
Definition grz_haveW_stmt : Prop := ltac:(rgs_close grz_haveW_spec).
Definition grp_more_stmt : Prop := ltac:(rgs_close grp_more_spec).
Definition grp_exit_stmt : Prop := ltac:(rgs_close grp_exit_spec).
Definition grsg_to_fetch_stmt : Prop := ltac:(rgs_close grsg_to_fetch_spec).

 
Definition gz_read_g_segments : Prop :=
  grmg_to_fetch_stmt /\ grmg_to_gzip_stmt /\ grmg_to_copy_stmt /\ grc_read_stmt /\ grc_more_stmt /\ grc_full_stmt
  /\ grc_eof_stmt /\ grc_err_stmt /\ grc_err_again_stmt /\ grc_err_strerr_stmt /\ grc_err_flag_stmt
  /\ grz_haveW_stmt /\ grp_more_stmt /\ grp_exit_stmt /\ grsg_to_fetch_stmt.




Local Ltac ctx_all :=
  intros A lo mode fd path size want inp outp direct how start level strategy reset seek msg pad1 ni ti to zp1 zp2
         HA HAlo Hlo.
Local Ltac ctx_head :=
  intros A lo mode fd path size want inp outp direct how start level strategy reset seek msg pad1 HA HAlo Hlo.
Local Ltac ctx_min := intros A lo HA HAlo Hlo.

 
 
 

Theorem grmg_to_fetch_ok : grmg_to_fetch_stmt.
Proof.
  unfold grmg_to_fetch_stmt, grmg_to_fetch_spec. ctx_all.
  intros until m. intros GH ZP HE HW Her Hain Hhow Hsz HL.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_MAIN, PC_GRD_MFETCH, GZ_FETCH.
  do 2 zs. br_true. do 2 zs. br_true. do 2 zs.
  destruct (Z.eq_dec eof 0) as [E0|E0].
  - subst eof. br_true. do 2 zs.
    destruct (Z.eq_dec how 0) as [W0|W0].
    + subst how. br_true. do 2 zs.
      apply evt_done. do 4 eexists. reflexivity.
    + assert (Hs : len < 2 * size) by (destruct HW as [E|E]; [contradiction| exact E]).
      br_false. do 4 zs. rewrite ?grd_swrap_shl1 by lia. br_false. do 2 zs.
      apply evt_done. do 4 eexists. reflexivity.
  - destruct HE as [HE|HE]; [contradiction|].
    br_false. do 3 zs. br_false. zs.
    destruct (Z.eq_dec how 0) as [W0|W0].
    + subst how. br_false. zs. do 2 zs.
      apply evt_done. do 4 eexists. reflexivity.
    + assert (Hs : len < 2 * size) by (destruct HW as [E|E]; [contradiction| exact E]).
      br_true. do 4 zs. rewrite ?grd_swrap_shl1 by lia. br_false. do 2 zs.
      apply evt_done. do 4 eexists. reflexivity.
Qed.

Theorem grmg_to_gzip_ok : grmg_to_gzip_stmt.
Proof.
  unfold grmg_to_gzip_stmt, grmg_to_gzip_spec. ctx_all.
  intros until m. intros GH ZP HE Hw0 Hw1 Her Hain Hw Hsz HL HB MI.
  pose proof (munch_refl [(A + 160, A + 176)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_MAIN, PC_GRD_MDEC, GDC_DECOMP.
  do 2 zs. br_true. do 2 zs. br_true. do 2 zs.
  destruct (Z.eq_dec eof 0) as [E0|E0].
  - subst eof. br_true. do 2 zs. br_false. do 4 zs. rewrite ?grd_swrap_shl1 by lia.
    br_true. zs. br_true. do 4 zs.
    apply evt_done. do 2 eexists. split; [reflexivity|].
    split; [unfold gz_head; exact GH|].
    split; [unfold zs_head; rewrite ?(Z.mod_small len 4294967296) in ZP by lia; exact ZP|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - destruct HE as [HE|HE]; [contradiction|].
    br_false. do 3 zs. br_false. zs. br_true. do 4 zs. rewrite ?grd_swrap_shl1 by lia.
    br_true. zs. br_true. do 4 zs.
    apply evt_done. do 2 eexists. split; [reflexivity|].
    split; [unfold gz_head; exact GH|].
    split; [unfold zs_head; rewrite ?(Z.mod_small len 4294967296) in ZP by lia; exact ZP|].
    split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Theorem grmg_to_copy_ok : grmg_to_copy_stmt.
Proof.
  unfold grmg_to_copy_stmt, grmg_to_copy_spec. ctx_all.
  intros until m. intros GH ZP HE HW Her Hain Hsz HL ER TP1 TP2 TP3 MI.
  assert (L12 : (12 <= length p0)%nat) by (eapply gz_head_pad0_len; exact GH).
  pose proof (munch_refl [(A, A + 136); (bv_unsigned tp + -164, bv_unsigned tp + -160)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo, TP3. subst how.
  unfold PC_GRD_MAIN, PC_GRC_LOOP.
  do 2 zs. br_true. do 2 zs. br_true. do 2 zs.
  destruct (Z.eq_dec eof 0) as [E0|E0].
  - subst eof. br_true. do 2 zs. br_false. do 4 zs. rewrite ?grd_swrap_shl1 by lia.
    br_true. zs. br_false.
     
    zs. zs. do 3 zs. zs. zs. zs. rewrite ?Z.sub_0_r, ?Z.add_0_r.
    apply evt_done. do 4 eexists. split; [reflexivity|].
    split; [apply head_again_set; [exact L12| exact GH]|].
    split; [eassumption|]. split; [exact MU|]. split; [exact WM| eassumption].
  - destruct HE as [HE|HE]; [contradiction|].
    br_false. do 3 zs. br_false. zs. br_true. do 4 zs. rewrite ?grd_swrap_shl1 by lia.
    br_true. zs. br_false.
    zs. zs. do 3 zs. zs. zs. zs. rewrite ?Z.sub_0_r, ?Z.add_0_r.
    apply evt_done. do 4 eexists. split; [reflexivity|].
    split; [apply head_again_set; [exact L12| exact GH]|].
    split; [eassumption|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

 
 
 

Theorem grc_read_ok : grc_read_stmt.
Proof.
  unfold grc_read_stmt, grc_read_spec. ctx_head.
  intros until m. intros GH HFD HH HL HB HB2.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRC_LOOP. do 3 zs.
  destruct (Z_lt_dec (len - h) 0x40000000) as [LT|GE].
  - br_true. do 5 zs. rewrite Z.min_l by lia. rewrite ?(Z.mod_small h 4294967296) by lia.
    apply evt_done. do 12 eexists. reflexivity.
  - br_false. do 6 zs. rewrite Z.min_r by lia. rewrite ?(Z.mod_small h 4294967296) by lia.
    apply evt_done. do 12 eexists. reflexivity.
Qed.

Theorem grc_more_ok : grc_more_stmt.
Proof.
  unfold grc_more_stmt, grc_more_spec. ctx_min.
  intros until m. intros HH HR HHR HL.
  unfold PC_GRC_RET. do 2 zs. rewrite (lts0_pos r) by lia. cbn [negb]. do 2 zs. br_true.
  apply evt_done. eexists. reflexivity.
Qed.

Theorem grc_full_ok : grc_full_stmt.
Proof.
  unfold grc_full_stmt, grc_full_spec. ctx_min.
  intros until m. intros HH HR HHR HHR' HL.
  unfold PC_GRC_RET. do 2 zs. rewrite (lts0_pos r) by lia. cbn [negb]. do 2 zs. br_false. do 2 zs.
  apply evt_done. eexists. reflexivity.
Qed.

Theorem grc_eof_ok : grc_eof_stmt.
Proof.
  unfold grc_eof_stmt, grc_eof_spec. ctx_head.
  intros until m. intros GH HH HL MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRC_RET. do 2 zs. br_true. zs. br_false. do 3 zs.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [unfold gz_head; exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Theorem grc_err_ok : grc_err_stmt.
Proof.
  unfold grc_err_stmt, grc_err_spec. ctx_head.
  intros until m. intros GH L12 C HP He HEG HH MI.
  assert (L12' : (12 <= length (pad0_ag 0 p0))%nat) by (eapply gz_head_pad0_len; exact GH).
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo, HP.
  unfold PC_GRC_RET.
  do 2 zs. rewrite lts_0_m1. cbn [negb]. zs. rewrite ?lts_m1_0. cbn [negb].
  destruct (Z.eq_dec e 11) as [E11|N11].
  - destruct HEG as [HEG|G0]; [exfalso; exact (HEG E11)|]. subst h.
    zs. zs. br_false. zs. zs. br_false. zs. zs.
    apply evt_done. do 2 eexists. split; [reflexivity|].
    rewrite (proj2 (Z.eqb_eq e 11) E11).
    split; [rewrite <- (pad0_ag_ag 1 0 p0 L12); apply head_again_set; [exact L12'| exact GH]|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - zs. zs. br_true. zs.
    apply evt_done. do 2 eexists. split; [reflexivity|].
    rewrite (proj2 (Z.eqb_neq e 11) N11).
    split; [unfold gz_head; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Theorem grc_err_again_ok : grc_err_again_stmt.
Proof.
  unfold grc_err_again_stmt, grc_err_again_spec. ctx_head.
  intros until m. intros GH L12 C HP HH MI.
  assert (L12' : (12 <= length (pad0_ag 0 p0))%nat) by (eapply gz_head_pad0_len; exact GH).
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo, HP.
  unfold PC_GRC_RET.
  do 2 zs. rewrite lts_0_m1. cbn [negb]. zs. rewrite ?lts_m1_0. cbn [negb].
  zs. zs. br_false. zs. zs. br_true. do 2 zs.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [rewrite <- (pad0_ag_ag 1 0 p0 L12); apply head_again_set; [exact L12'| exact GH]|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Theorem grc_err_strerr_ok : grc_err_strerr_stmt.
Proof.
  unfold grc_err_strerr_stmt, grc_err_strerr_spec. ctx_min.
  intros until m. unfold PC_GRC_STRERR_RET, PC_GRC_GZERR_RET, GAV_GZERROR.
  do 4 zs. apply evt_done. reflexivity.
Qed.

Theorem grc_err_flag_ok : grc_err_flag_stmt.
Proof.
  unfold grc_err_flag_stmt, grc_err_flag_spec. ctx_min.
  intros until m. unfold PC_GRC_GZERR_RET, PC_GRP.
  do 2 zs. apply evt_done. reflexivity.
Qed.

 
 
 

Theorem grz_haveW_ok : grz_haveW_stmt.
Proof.
  unfold grz_haveW_stmt, grz_haveW_spec. ctx_min.
  intros until m. intros GH HK MI.
  pose proof (munch_refl [(A, A + 4)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_MDEC, PC_GRP. do 3 zs.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

 
 
 

Theorem grp_more_ok : grp_more_stmt.
Proof.
  unfold grp_more_stmt, grp_more_spec. ctx_head.
  intros until m. intros [j FR] STK LO1 SP63 GH HK HL HP1 HP2 HB1 HB2 HG MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRP, PC_GRD_MAIN. do 9 zs. br_false. zs. br_true.
  rewrite ?(Z.mod_small k 4294967296) in GH by lia. rewrite ?(Z.mod_small k 4294967296) by lia.
  apply evt_done. unfold grd_main. do 21 eexists. split; [reflexivity|].
  split; [eexists; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Theorem grp_exit_ok : grp_exit_stmt.
Proof.
  unfold grp_exit_stmt, grp_exit_spec. ctx_head.
  intros until m. intros [j FR] STK LO1 SP63 GH HK HL Hx Hf HP1 HP2 HB1 HB2 HG MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRP, PC_GRD_EXIT. do 9 zs.
  destruct (Z.eq_dec (len - k) 0) as [E0|N0].
  - br_true.
    rewrite ?(Z.mod_small k 4294967296) in GH by lia. rewrite ?(Z.mod_small k 4294967296) by lia.
    apply evt_done. unfold grd_exit. do 25 eexists. split; [reflexivity|].
    split; [eexists; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - assert (Hf0 : f <> 0) by (destruct Hx as [E|E]; [contradiction| exact E]).
    br_false. zs. br_false. zs.
    rewrite ?(Z.mod_small k 4294967296) in GH by lia. rewrite ?(Z.mod_small k 4294967296) by lia.
    apply evt_done. unfold grd_exit. do 25 eexists. split; [reflexivity|].
    split; [eexists; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
Qed.

 
 
 

Theorem grsg_to_fetch_ok : grsg_to_fetch_stmt.
Proof.
  unfold grsg_to_fetch_stmt, grsg_to_fetch_spec. ctx_all.
  intros until m. intros GH ZP HE HAI Her Hain.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_SKIP, PC_GRD_SFETCH, GZ_FETCH.
  do 2 zs. br_true. do 2 zs. br_false. do 2 zs. br_false. do 2 zs.
  apply evt_done. eexists. reflexivity.
Qed.

 
Theorem gz_read_g_segments_ok : gz_read_g_segments.
Proof.
  unfold gz_read_g_segments.
  refine (conj grmg_to_fetch_ok (conj grmg_to_gzip_ok (conj grmg_to_copy_ok (conj grc_read_ok (conj grc_more_ok
          (conj grc_full_ok (conj grc_eof_ok (conj grc_err_ok (conj grc_err_again_ok (conj grc_err_strerr_ok
          (conj grc_err_flag_ok (conj grz_haveW_ok (conj grp_more_ok (conj grp_exit_ok grsg_to_fetch_ok)))))))))))))).
Qed.
