(*                       (api r2          PLAIN, lps         ): D17b/DP/Tr2/Pf/P_S01_T_proof.v = the proof of segment P_S01_T
   (D17b/DP/Tr2/Seg/P_S01_T.frag_T_stmtP), made from the 11-15 D17b/DP/Sp/P_fr_T.v by                       the r2 walk
   (Tr2/Pf/P_tr_T), frame 1328, band A at SPF+80, the op spill word and the FNV prime at SPF+264 / +272, line @280,
   cfgA in s6 and L in s10, two spine flags.
                        (   , P_S01_T split;                     ; SUPERSEDES           's         ): proof-only.
   frag_T_proof's Qed (3.1 s u) is split: EXT's proof and the tail after EXT are Section lemmas frag_T_ext /
   frag_T_tail; three local fixes (lazy 4096 cell size, clear - SP16 before two div/mod lia). Statement unchanged. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import F_allocinj RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Sp Require Import PSpPres. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_tr_T.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep DriverD ArmSpec DslPrimD DslRunD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Seg Require Import SegBase P_S01_T.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** ** pure facts: the decoded mode, slices of the content *)
Lemma land3_mod4 : forall c0, 0 <= c0 < 256 -> Z.land c0 3 = c0 mod 4.
Proof.
  intros c0 H. pose proof (byte_cases (fun c => Z.land c 3 =? c mod 4)%bool ltac:(vm_compute; reflexivity) c0 H) as E.
  apply Z.eqb_eq in E. exact E.
Qed.
Lemma cfg_terse_testbit : forall c0, 0 <= c0 < 256 -> cfg_terse c0 = zb (Z.testbit c0 2).
Proof.
  intros c0 H. pose proof (byte_cases (fun c => cfg_terse c =? zb (Z.testbit c 2))%bool ltac:(vm_compute; reflexivity) c0 H) as E.
  apply Z.eqb_eq in E. exact E.
Qed.
Lemma cfg_step_max_shiftl : forall c0, 0 <= c0 < 256 -> cfg_step_max c0 = Z.shiftl 1024 (2 * ((c0 / 8) mod 4)).
Proof.
  intros c0 H. pose proof (byte_cases (fun c => cfg_step_max c =? Z.shiftl 1024 (2 * ((c / 8) mod 4)))%bool ltac:(vm_compute; reflexivity) c0 H) as E.
  apply Z.eqb_eq in E. exact E.
Qed.

Lemma bytes_at_skipn : forall m A bs k, bytes_at psegs m A bs -> (k <= length bs)%nat -> bytes_at psegs m (A + Z.of_nat k) (skipn k bs).
Proof.
  intros m A bs k H Hk. rewrite <- (firstn_skipn k bs) in H. apply (proj1 (bytes_at_app psegs m A _ _)) in H. destruct H as [_ H].
  rewrite length_firstn, Nat.min_l in H by exact Hk. exact H.
Qed.
Lemma bytes_at_firstn : forall m A bs n, bytes_at psegs m A bs -> bytes_at psegs m A (firstn n bs).
Proof.
  intros m A bs n H. rewrite <- (firstn_skipn n bs) in H. apply (proj1 (bytes_at_app psegs m A _ _)) in H. destruct H as [H _]. exact H.
Qed.

Lemma to_bytes_firstn : forall n l, to_bytes (firstn n l) = firstn n (to_bytes l).
Proof. intros. unfold to_bytes. rewrite firstn_map. reflexivity. Qed.
Lemma to_bytes_skipn : forall n l, to_bytes (skipn n l) = skipn n (to_bytes l).
Proof. intros. unfold to_bytes. rewrite skipn_map. reflexivity. Qed.
Lemma zbytes_to_bytes : forall l, zbytes l = to_bytes l.
Proof. reflexivity. Qed.

Lemma sched_ext_firstn_skipn : forall cfg : list Z, (2 <= length cfg)%nat -> sched_ext cfg = firstn 4096 (skipn 2 cfg).
Proof.
  intros cfg H. destruct cfg as [|a [|b e]]; cbn in H; try lia. unfold sched_ext. rewrite ltakeN_firstn. reflexivity.
Qed.
Lemma sched_ext_short : forall cfg : list Z, (length cfg <= 2)%nat -> sched_ext cfg = [].
Proof.
  intros cfg H. destruct cfg as [|a [|b [|c e]]]; cbn in H; try lia; try reflexivity.
Qed.

Lemma firstn_min_len : forall {A} (n : nat) (l : list A), firstn n l = firstn (Nat.min n (length l)) l.
Proof.
  intros A n l. destruct (Nat.le_gt_cases n (length l)) as [LE|GT].
  - rewrite Nat.min_l by exact LE. reflexivity.
  - rewrite Nat.min_r by lia. rewrite firstn_all, firstn_all2 by lia; reflexivity.
Qed.

Section FrT.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.

  (**               (P_S01_T split): EXT's proof (          's text, l.156-182 of         ) as a Section lemma, so its
      kernel check is this lemma's Qed, not frag_T_proof's. Made from a Show dump by             's                  
      (premises = the context entries the text uses, with their names; a let-bound name is a variable with its equation);
      image addresses written by name. *)
  Lemma frag_T_ext :
    forall (sp : word)
      (gp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (A : Z)
      (cap : Z)
      (L : Z)
      (content : list Z)
      (AB : Z)
      (lo : Z)
      (FBC : Forall (fun c : Z => 0 <= c < 256) content)
      (LC : zlength content <= cap)
      (CAP : cap <= 2 ^ 26)
      (L0 : 0 <= L)
      (L6 : 6 + L <= zlength content)
      (el : word)
      (ext : list byte)
      (LEXT : length ext = 4096%nat)
      (usp : Z)
      (Eusp : usp = bv_unsigned sp)
      (SAB : usp <= AB)
      (AB47 : AB <= 2 ^ 47)
      (CE : ATOP <= lo)
      (LO : lo <= usp - (1344 + 65536))
      (SP16 : usp mod 16 = 0)
      (HPE : AddrP.d_allocinj_ext = AddrP.d_allocinj_ext)
      (HPB : AddrP.d_allocinj_armed = AddrP.d_allocinj_armed)
      (AL : 140735332483072 <= ATOP)
      (R1 : 0 < A)
      (R2 : A mod 16 = 0)
      (R3 : 0 <= cap)
      (R4 : A + cap <= ATOP)
      (R5 : A + cap <= 65536 \/ AddrP.img_hi <= A)
      (config : list Z)
      (Econfig : config = hdr_config L content)
      (SPR : 0 <= usp < 2 ^ 64)
      (LEN : length (zbytes content) = length content)
      (CLEN : length config = Z.to_nat L)
      (FBCF : Forall (fun b : Z => 0 <= b < 256) config)
      (m1 : mem)
      (y12 : word)
      (ST1 : stk psegs m1 lo (usp - 1328))
      (PB1 : u8ro psegs m1 (A + 2) (to_bytes config))
      (MI1 : mem_inv psegs m1)
      (HPS' : PDSL_STATICS = AddrP.d_dsl_alloc_armed)
      (HPE' : PAEF_EXT = AddrP.d_allocinj_ext)
      (HPB' : PAEF_BLOCK = AddrP.d_allocinj_armed)
      (AEFc1 : rw_cells psegs m1 (PAEF_BLOCK + 16) [C8 el])
      (AEFd1 : rw_cells psegs m1 PAEF_EXT [CB 4096 ext]),
    evt psegs (fun ms2 : machine_state => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m2 : mem), ms2 = MS (mkR (Z_to_bv 64 (addr! (AddrP.f_target_run + 0xa0))) (Z_to_bv 64 (usp - 1328)) gp (Z_to_bv 64 RATP) t0' t1' t2' (Z_to_bv 64 (t0_c0 L (to_bytes config))) (Z_to_bv 64 (t0_c0 L (to_bytes config) ≫ 2)) a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 (Z_to_bv 64 (A + 2)) s7 s8 s9 (Z_to_bv 64 L) s11 t3' t4' t5' t6') FR (Z_to_bv 64 (addr! (AddrP.f_target_run + 0xa0))) fc None m2 (seg_rom psegs) /\ munch [(usp - 1328 - ALLOCINJ_EXTEND_DEPTH, usp - 1328); (PAEF_EXT, PAEF_EXT + 4096); (PAEF_BLOCK + 16, PAEF_BLOCK + 24)] m1 m2 /\ wmono psegs m1 m2 /\ mem_inv psegs m2 /\ stk psegs m2 lo (usp - 1328) /\ rw_cells psegs m2 (PAEF_BLOCK + 16) [C8 (Z_to_bv 64 (zlength (sched_ext config)))] /\ exists rest : list byte, length rest = (4096 - length (sched_ext config))%nat /\ rw_cells psegs m2 PAEF_EXT [CB 4096 (map (Z_to_bv 8) (sched_ext config) ++ rest)]) (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_target_run + 0xa0))) (Z_to_bv 64 (usp - 1328)) gp (Z_to_bv 64 RATP) t0 t1 t2 (Z_to_bv 64 (t0_c0 L (to_bytes config))) (Z_to_bv 64 (t0_c0 L (to_bytes config) ≫ 2)) (Z_to_bv 64 (if L <? 3 then 0 else A + 2 + 2)) (Z_to_bv 64 (if L <? 3 then 0 else L - 2)) y12 (Z_to_bv 64 (zlength content - 6 - L)) a4 a5 a6 a7 s2 s3 s4 s5 (Z_to_bv 64 (A + 2)) s7 s8 s9 (Z_to_bv 64 L) s11 t3 t4 t5 t6) FR (Z_to_bv 64 AddrP.f_tramp_alloc_extend) fc None m1 (seg_rom psegs)).
  Proof.
    intros sp gp t0 t1 t2 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s11 t3 t4 t5 t6 FR fc A cap L content AB lo FBC LC CAP L0 L6 el ext LEXT usp Eusp SAB AB47 CE LO SP16 HPE HPB AL R1 R2 R3 R4 R5 config Econfig SPR LEN CLEN FBCF m1 y12 ST1 PB1 MI1 HPS' HPE' HPB' AEFc1 AEFd1.
      destruct (Z.ltb_spec L 3) as [LT3|GE3].
      - eapply evt_mono; [eapply (allocinj_alloc_extend_null_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc m1 lo el ext);
          rewrite ?unsigned_lit by lia; [exact ST1| unfold ALLOCINJ_EXTEND_DEPTH; lia| lia| exact AEFc1| exact AEFd1| exact MI1| reflexivity| reflexivity]|].
        cbv beta. intros ms2 PO. unfold allocinj_extend_post in PO. rewrite ?unsigned_lit in PO by lia.
        destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m2 & -> & MU2 & WM2 & MI2 & ST2 & LC2 & EX2).
        rewrite (ret_pc_even (addr! (AddrP.f_target_run + 0xa0))) by lia.
        exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, m2. split; [reflexivity|]. split; [exact MU2|]. split; [exact WM2|]. split; [exact MI2|].
        split; [exact ST2|]. rewrite sched_ext_short by (rewrite CLEN; lia). cbn [zlength length map app Z.of_nat]. split; [exact LC2|].
        exists ext. split; [rewrite LEXT; reflexivity| exact EX2].
      - assert (SRC : bytes_at psegs m1 (A + 2 + 2) (firstn (Z.to_nat (Z.min (L - 2) 4096)) (to_bytes (skipn 2 config)))).
        { apply bytes_at_firstn. rewrite to_bytes_skipn. replace (A + 2 + 2) with (A + 2 + Z.of_nat 2) by lia.
          apply bytes_at_skipn; [| rewrite to_bytes_length, CLEN; lia]. unfold u8ro in PB1. exact PB1. }
        eapply evt_mono; [eapply (allocinj_alloc_extend_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc m1 lo el ext _ (A + 2 + 2) (L - 2));
          rewrite ?unsigned_lit by lia; [exact ST1| unfold ALLOCINJ_EXTEND_DEPTH; lia| lia| exact AEFc1| exact AEFd1| exact SRC
          | rewrite length_firstn, to_bytes_length, length_skipn, CLEN; lia| unfold PAEF_EXT; unfold zlength in *; lia| left; unfold ALLOCINJ_EXTEND_DEPTH; unfold zlength in *; lia| exact MI1| reflexivity| reflexivity| lia| lia| lia]|].
        cbv beta. intros ms2 PO. unfold allocinj_extend_post in PO. rewrite ?unsigned_lit in PO by lia.
        destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m2 & -> & MU2 & WM2 & MI2 & ST2 & LC2 & EX2).
        rewrite (ret_pc_even (addr! (AddrP.f_target_run + 0xa0))) by lia.
        exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, m2. split; [reflexivity|]. split; [exact MU2|]. split; [exact WM2|]. split; [exact MI2|].
        split; [exact ST2|].
        assert (ES : sched_ext config = firstn 4096 (skipn 2 config)) by (apply sched_ext_firstn_skipn; rewrite CLEN; lia).
        assert (EL : zlength (sched_ext config) = Z.min (L - 2) 4096) by (rewrite ES; unfold zlength; rewrite length_firstn, length_skipn, CLEN; lia).
        rewrite EL. split; [exact LC2|].
        exists (skipn (Z.to_nat (Z.min (L - 2) 4096)) ext). split; [rewrite length_skipn, LEXT; unfold zlength in EL; lia|].
        rewrite ES.
        replace (map (Z_to_bv 8) (firstn 4096 (skipn 2 config))) with (firstn (Z.to_nat (Z.min (L - 2) 4096)) (to_bytes (skipn 2 config))); [exact EX2|].
        unfold to_bytes. rewrite <- firstn_map. rewrite (firstn_min_len 4096%nat). f_equal. rewrite length_map, length_skipn, CLEN. lia.
  Qed.

  (**               (P_S01_T split): the proof after EXT (          's /           's text, l.183-301 of         ) as a
      Section lemma; its first sentence restores the proof's four set-names. Same generator and naming as frag_T_ext. *)
  Lemma frag_T_tail :
    forall (ra : word)
      (sp : word)
      (gp : word)
      (t0 : word)
      (t1 : word)
      (t2 : word)
      (s0 : word)
      (s1 : word)
      (a4 : word)
      (a5 : word)
      (a6 : word)
      (a7 : word)
      (s2 : word)
      (s3 : word)
      (s4 : word)
      (s5 : word)
      (s6 : word)
      (s7 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (t3 : word)
      (t4 : word)
      (t5 : word)
      (t6 : word)
      (FR : bvmap 5 word)
      (fc : bv 32)
      (m : mem)
      (st : PState)
      (LB : list block)
      (p : bptr)
      (A : Z)
      (cap : Z)
      (L : Z)
      (content : list Z)
      (AB : Z)
      (lo : Z)
      (errv : word)
      (bitmap : Z)
      (HP : RHEAP st LB m)
      (INB : In (p, A, cap) LB)
      (FBC : Forall (fun c : Z => 0 <= c < 256) content)
      (LC : zlength content <= cap)
      (CAP : cap <= 2 ^ 26)
      (L0 : 0 <= L)
      (L6 : 6 + L <= zlength content)
      (EBM : bitmap = hdr_bitmap L content)
      (AEFa : rw_cells psegs m AddrP.d_allocinj_armed [C1 (Z_to_bv 8 1)])
      (AEFb : rw_cells psegs m (AddrP.d_allocinj_armed + 4) [C4 (Z_to_bv 64 bitmap); C4 Startup_kit.z64])
      (p1 : list byte)
      (p2 : list byte)
      (LP1 : length p1 = 3%nat)
      (LP2 : length p2 = 3%nat)
      (STC : rw_cells psegs m AddrP.d_dsl_alloc_armed [C1 (Z_to_bv 8 1); CB 3 p1; C1 (Z_to_bv 8 0); CB 3 p2; C8 (wz 0); C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 48 (repeat (Z_to_bv 8 0) 48)])
      (AUX : rauxv_ok m AB)
      (usp : Z)
      (Eusp : usp = bv_unsigned sp)
      (SAB : usp <= AB)
      (AB47 : AB <= 2 ^ 47)
      (CE : ATOP <= lo)
      (LO : lo <= usp - (1344 + 65536))
      (ERR : rw_cells psegs m (addr! (AddrP.d_builtin_tls + 0x24)) [C4 errv])
      (UP : stdout_ptr_cells m)
      (UR : prelro_cells0 m)
      (FRM : frm0 fc)
      (SO : stdout_file m (ps_so st))
      (SP16 : usp mod 16 = 0)
      (HPE : AddrP.d_allocinj_ext = AddrP.d_allocinj_ext)
      (HPB : AddrP.d_allocinj_armed = AddrP.d_allocinj_armed)
      (AL : 140735332483072 <= ATOP)
      (R1 : 0 < A)
      (R2 : A mod 16 = 0)
      (R3 : 0 <= cap)
      (R4 : A + cap <= ATOP)
      (R5 : A + cap <= 65536 \/ AddrP.img_hi <= A)
      (config : list Z)
      (Econfig : config = hdr_config L content)
      (payload : list Z)
      (Epayload : payload = hdr_payload L content)
      (c0 : Z)
      (Ec0 : c0 = nth 0 config 0)
      (SPR : 0 <= usp < 2 ^ 64)
      (LEN : length (zbytes content) = length content)
      (CLEN : length config = Z.to_nat L)
      (PLEN : zlength payload = zlength content - 6 - L)
      (FBCF : Forall (fun b : Z => 0 <= b < 256) config)
      (FBP : Forall (fun b : Z => 0 <= b < 256) payload)
      (C0R : 0 <= c0 < 256)
      (CFGB : bytes_at psegs m (A + 2) (to_bytes config))
      (PAYB : bytes_at psegs m (A + 6 + L) (to_bytes payload))
      (m1 : mem)
      (scr : list byte)
      (zs : list Z)
      (hn : Z)
      (pr : Z)
      (line : list byte)
      (vjunk : list byte)
      (loc : list byte)
      (y12 : word)
      (ZL : length zs = 23%nat)
      (SC : rw_cells psegs m1 (usp - 1328) [CB 80 scr])
      (BD : rw_cells psegs m1 (usp - 1328 + 80) (band_of (t0_band zs (A + 6 + L) (zlength content - 6 - L) (t0_seed L (to_bytes config)))))
      (HN : rw_cells psegs m1 (usp - 1328 + 264) [C8 (Z_to_bv 64 hn); C8 (Z_to_bv 64 pr)])
      (LN : rw_cells psegs m1 (usp - 1328 + 280) [CB 240 line])
      (VJ : rw_cells psegs m1 (usp - 1328 + 520) [CB 648 vjunk])
      (LOC : rw_cells psegs m1 (usp - 1328 + 1168) [CB 56 loc])
      (SV : rw_cells psegs m1 (usp - 1328 + 1224) (saves_cells s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra))
      (MU1 : munch [(usp - 1328, usp)] m m1)
      (WM1 : wmono psegs m m1)
      (HPS' : PDSL_STATICS = AddrP.d_dsl_alloc_armed)
      (HPE' : PAEF_EXT = AddrP.d_allocinj_ext)
      (HPB' : PAEF_BLOCK = AddrP.d_allocinj_armed)
      (T1f : forall (A1 : Z) (cs : list cell), rw_cells psegs m A1 cs -> A1 + Z.of_nat (cells_size cs) <= usp - 1328 \/ usp <= A1 -> rw_cells psegs m1 A1 cs)
      (EXT : evt psegs (fun ms2 : machine_state => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m2 : mem), ms2 = MS (mkR (Z_to_bv 64 (addr! (AddrP.f_target_run + 0xa0))) (Z_to_bv 64 (usp - 1328)) gp (Z_to_bv 64 RATP) t0' t1' t2' (Z_to_bv 64 (t0_c0 L (to_bytes config))) (Z_to_bv 64 (t0_c0 L (to_bytes config) ≫ 2)) a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 (Z_to_bv 64 (A + 2)) s7 s8 s9 (Z_to_bv 64 L) s11 t3' t4' t5' t6') FR (Z_to_bv 64 (addr! (AddrP.f_target_run + 0xa0))) fc None m2 (seg_rom psegs) /\ munch [(usp - 1328 - ALLOCINJ_EXTEND_DEPTH, usp - 1328); (PAEF_EXT, PAEF_EXT + 4096); (PAEF_BLOCK + 16, PAEF_BLOCK + 24)] m1 m2 /\ wmono psegs m1 m2 /\ mem_inv psegs m2 /\ stk psegs m2 lo (usp - 1328) /\ rw_cells psegs m2 (PAEF_BLOCK + 16) [C8 (Z_to_bv 64 (zlength (sched_ext config)))] /\ exists rest : list byte, length rest = (4096 - length (sched_ext config))%nat /\ rw_cells psegs m2 PAEF_EXT [CB 4096 (map (Z_to_bv 8) (sched_ext config) ++ rest)]) (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_target_run + 0xa0))) (Z_to_bv 64 (usp - 1328)) gp (Z_to_bv 64 RATP) t0 t1 t2 (Z_to_bv 64 (t0_c0 L (to_bytes config))) (Z_to_bv 64 (t0_c0 L (to_bytes config) ≫ 2)) (Z_to_bv 64 (if L <? 3 then 0 else A + 2 + 2)) (Z_to_bv 64 (if L <? 3 then 0 else L - 2)) y12 (Z_to_bv 64 (zlength content - 6 - L)) a4 a5 a6 a7 s2 s3 s4 s5 (Z_to_bv 64 (A + 2)) s7 s8 s9 (Z_to_bv 64 L) s11 t3 t4 t5 t6) FR (Z_to_bv 64 AddrP.f_tramp_alloc_extend) fc None m1 (seg_rom psegs))),
    evt psegs (fun ms' : machine_state => exists (x1 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x28 x29 x30 x31 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (s : pslots), ms' = MS (hregsP {| ac_sp := usp - 1328; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_pay := A + 6 + L; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_k := t_pconst A L content config |} 0 x1 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x19 x28 x29 x30 x31) FR' (Z_to_bv 64 P_REPEAT_HEAD) fc' None m' (seg_rom psegs) /\ frm0 fc' /\ RepHeadP {| ac_sp := usp - 1328; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_pay := A + 6 + L; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_k := t_pconst A L content config |} (init_dstate (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) bitmap config payload) st m' /\ spriv {| ac_sp := usp - 1328; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_pay := A + 6 + L; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_k := t_pconst A L content config |} s {| sv27 := s11; sv26 := s10; sv25 := s9; sv24 := s8; sv23 := s7; sv22 := s6; sv21 := s5; sv20 := s4; sv19 := s3; sv18 := s2; sv9 := s1; sv8 := s0; sv1 := ra |} m' /\ slots_inv {| ac_sp := usp - 1328; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_pay := A + 6 + L; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_k := t_pconst A L content config |} {| k_prog := payload; k_cfg := config; k_repeats := 1 + c0 mod 4; k_terse := Z.testbit c0 2; k_step_max := 1024 ≪ (2 * ((c0 / 8) mod 4)) |} s /\ flags_slots s false /\ spctx_ok {| ac_sp := usp - 1328; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_pay := A + 6 + L; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_k := t_pconst A L content config |} {| k_prog := payload; k_cfg := config; k_repeats := 1 + c0 mod 4; k_terse := Z.testbit c0 2; k_step_max := 1024 ≪ (2 * ((c0 / 8) mod 4)) |} /\ presP {| ac_sp := usp - 1328; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_pay := A + 6 + L; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_k := t_pconst A L content config |} (winF {| ac_sp := usp - 1328; ac_gp := bv_unsigned gp; ac_buf := (p, A, cap); ac_lb := LB; ac_pay := A + 6 + L; ac_cfg := A + 2; ac_lo := lo; ac_ab := AB; ac_k := t_pconst A L content config |}) m m') (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_target_run + 0xa0))) (Z_to_bv 64 (usp - 1328)) gp (Z_to_bv 64 AddrP.tp_val) t0 t1 t2 (Z_to_bv 64 (t0_c0 L (to_bytes config))) (Z_to_bv 64 (t0_c0 L (to_bytes config) ≫ 2)) (Z_to_bv 64 (if L <? 3 then 0 else A + 2 + 2)) (Z_to_bv 64 (if L <? 3 then 0 else L - 2)) y12 (Z_to_bv 64 (zlength content - 6 - L)) a4 a5 a6 a7 s2 s3 s4 s5 (Z_to_bv 64 (A + 2)) s7 s8 s9 (Z_to_bv 64 L) s11 t3 t4 t5 t6) FR (Z_to_bv 64 AddrP.f_tramp_alloc_extend) fc None m1 (seg_rom psegs)).
  Proof.
    intros ra sp gp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m st LB p A cap L content AB lo errv bitmap HP INB FBC LC CAP L0 L6 EBM AEFa AEFb p1 p2 LP1 LP2 STC AUX usp Eusp SAB AB47 CE LO ERR UP UR FRM SO SP16 HPE HPB AL R1 R2 R3 R4 R5 config Econfig payload Epayload c0 Ec0 SPR LEN CLEN PLEN FBCF FBP C0R CFGB PAYB m1 scr zs hn pr line vjunk loc y12 ZL SC BD HN LN VJ LOC SV MU1 WM1 HPS' HPE' HPB' T1f EXT.
    subst c0 payload config usp. set (usp := bv_unsigned sp) in *. set (config := hdr_config L content) in *. set (payload := hdr_payload L content) in *. set (c0 := nth 0 config 0) in *.
    eapply evt_cut; [exact EXT|]. cbv beta. clear EXT.
    intros ms2 (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m2 & -> & MU2 & WM2 & MI2 & ST2 & LC2 & (rest & LR2 & EX2)).
    unfold ALLOCINJ_EXTEND_DEPTH in MU2.
    assert (T2f : forall A1 cs, rw_cells psegs m1 A1 cs ->
              disjoint_from [(usp - 1328 - 16, usp - 1328); (PAEF_EXT, PAEF_EXT + 4096); (PAEF_BLOCK + 16, PAEF_BLOCK + 24)] A1 (Z.of_nat (cells_size cs)) ->
              rw_cells psegs m2 A1 cs).
    { intros A1 cs H D. eapply rw_cells_transport; [exact H| exact MU2| exact WM2| exact D]. }
    assert (EC0 : t0_c0 L (to_bytes config) = c0).
    { unfold t0_c0, c0. destruct (Z.eqb_spec L 0) as [L00|L00].
      - rewrite nth_overflow by (rewrite CLEN; lia). reflexivity.
      - rewrite zbyte_at_to_bytes by (try exact FBCF; lia). unfold znth. cbn. reflexivity. }
    rewrite EC0.
    assert (ESEED : t0_seed L (to_bytes config) = seed_of (nth 1 config 0)).
    { unfold t0_seed, seed_of, P_RNG_XOR. destruct (Z.ltb_spec L 2) as [L2|L2].
      - rewrite nth_overflow by (rewrite CLEN; lia). rewrite Z.lxor_0_r. cbn. reflexivity.
      - rewrite zbyte_at_to_bytes by (try exact FBCF; lia). unfold znth. cbn [Z.ltb Z.to_nat Pos.to_nat].
        assert (B1 : 0 <= nth 1 config 0 < 256) by (exact (proj1 (Forall_forall _ _) FBCF _ (@nth_In _ 1 config 0 ltac:(rewrite CLEN; lia)))).
        rewrite Z.lxor_comm. destruct (Z.eqb_spec (Z.lxor 11400714819323198485 (nth 1 config 0)) 0) as [E0|NE]; [| reflexivity].
        exfalso. apply (proj1 (Z.lxor_eq_0_iff _ _)) in E0. lia. }
    assert (BD2 : rw_cells psegs m2 (usp - 1328 + 80) (band_of (t0_band zs (A + 6 + L) (zlength content - 6 - L) (t0_seed L (to_bytes config))))).
    { apply (T2f _ _ BD). unfold band_of. cbn. pose proof ATOP_lo as AL0. unfold PTARGET_RUN_STACK in *. lia. }   (*            Orig r4: the run constant and the statics values for lia *)
    assert (STC2 : rw_cells psegs m2 PDSL_STATICS [C1 (Z_to_bv 8 1); CB 3 p1; C1 (Z_to_bv 8 0); CB 3 p2; C8 (wz 0); C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 48 (repeat (Z_to_bv 8 0) 48)]).
    { apply (T2f _ _ ltac:(apply (T1f _ _ STC); cbn; pose proof ATOP_lo; unfold PTARGET_RUN_STACK in *; assert (PDSL_STATICS = AddrP.d_dsl_alloc_armed) by reflexivity; lia)). cbn. assert (PAEF_EXT = AddrP.d_allocinj_ext) by reflexivity. assert (PAEF_BLOCK = AddrP.d_allocinj_armed) by reflexivity. lia. }
    assert (UP2 : stdout_ptr_cells m2).
    { unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in UP |- *. destruct UP as [Ua Ub].
      split; [apply (T2f _ _ ltac:(apply (T1f _ _ Ua); cbn; lia)); cbn; lia| apply (T2f _ _ ltac:(apply (T1f _ _ Ub); cbn; lia)); cbn; lia]. }
    assert (HN2 : rw_cells psegs m2 (usp - 1328 + 264) [C8 (Z_to_bv 64 hn); C8 (Z_to_bv 64 pr)]) by (apply (T2f _ _ HN); cbn; lia).
    change (addr! (AddrP.f_target_run + 0xa0)) with P_T1_ENTRY.
    eapply (tr_T1 _ (usp - 1328) c0 (A + 2) L hn pr _ 1 0 0 0 0 0 p1 p2 (repeat (Z_to_bv 8 0) 48) m2 FR fc);
      [lia| lia| clear - SP16; Z.div_mod_to_equations; lia| exact C0R| lia| lia| lia| lia| exact LP1| exact LP2| apply repeat_length| exact BD2| exact HN2| unfold statics_cells, wz; unfold wz in STC2; exact STC2| exact UP2| exact MI2|].
    intros m3 y5 y6 y7 y11 y12' y13' y14 y15 y16 y17 BD3 HN3 STC3 UP3 MU3 WM3 MI3. apply evt_done. unfold PDSL_STATICS in MU3, STC3.
    assert (T3f : forall A1 cs, rw_cells psegs m2 A1 cs -> disjoint_from [(usp - 1328 + 80, usp - 1328 + 280); (PDSL_STATICS, PDSL_STATICS + 8)] A1 (Z.of_nat (cells_size cs)) ->
              rw_cells psegs m3 A1 cs).
    { intros A1 cs H D. eapply rw_cells_transport; [exact H| exact MU3| exact WM3| exact D]. }
    (* the heap predicate across the three footprints *)
    assert (HP1 : RHEAP st LB m1).
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU1| exact WM1|]. constructor; [left; cbn; lia| constructor]. }
    assert (HP2 : RHEAP st LB m2).
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP1| exact MU2| exact WM2|]. unfold rclient_write_ok, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP.
      constructor; [left; cbn; lia|]. constructor; [right; left; cbn; lia|]. constructor; [right; left; cbn; lia| constructor]. }
    assert (HP3 : RHEAP st LB m3).
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP2| exact MU3| exact WM3|]. unfold rclient_write_ok, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP.
      constructor; [left; cbn; lia|]. constructor; [right; left; cbn; lia| constructor]. }
    (* the band after T1 is the spine's PCONSTS over [t_pconst] *)
    assert (EK : t1_k c0 (A + 2) L (t0_band zs (A + 6 + L) (zlength content - 6 - L) (t0_seed L (to_bytes config))) = t_pconst A L content config).
    { unfold t1_k, t0_band, t_pconst. cbn [nth]. rewrite ESEED. reflexivity. }
    rewrite EK in BD3.
    unfold hregsP, lregsP, plregs, wz. cbn [ac_sp ac_gp ac_cfg ac_pay ac_lo ac_ab ac_buf ac_lb ac_k]. rewrite (MState.Z_to_bv_bv_unsigned gp).
    apply (proj1 (rw_cells_app psegs m3 (usp - 1328 + 264) [C8 (Z_to_bv 64 hn)] [C8 (Z_to_bv 64 P_FNV_PRIME)])) in HN3.
    destruct HN3 as [HN3 PR3]. cbn [cells_size csize] in PR3. replace (usp - 1328 + 264 + Z.of_nat 8) with (usp - 1328 + 272) in PR3 by lia.
    eexists (Z_to_bv 64 P_T1_ENTRY), y5, y6, y7, (Z_to_bv 64 (Z.land c0 3)), y11, y12', y13', y14, y15, y16, y17,
            s3, u3, u4, u5, u6, FR, fc, m3, (PSL 0 (nth 17 (t0_band zs (A + 6 + L) (zlength content - 6 - L) (t0_seed L (to_bytes config))) 0)).
    split; [reflexivity|]. split; [exact FRM|].
    split.
    { (* RepHeadP *)
      split; [| split; [| split]].
      - exists [CB 648 vjunk]. split; [| reflexivity].
        apply (T3f _ _ ltac:(apply (T2f _ _ VJ); cbn; lia)). cbn. lia.
      - exists 0, 1, p1, p2. cbn [Z.eqb] in STC3. repeat (split; [first [lia| assumption]|]). unfold PDSL_STATICS. exact STC3.
      - exact HP3.
      - exists errv. cbn [d_sched32 d_alloc_n d_cfg d_prog init_dstate fresh_dstate dtD_limits dtD_init zlib_targetDP zlib_targetD].
        unfold allocinj_cells, PAEF_BLOCK, PAEF_EXT, RERRNO, RATP.
        split. { split; [apply (T3f _ _ ltac:(apply (T2f _ _ ltac:(apply (T1f _ _ AEFa); cbn; lia)); cbn; lia)); cbn; lia|].
                 split; [apply (T3f _ _ ltac:(apply (T2f _ _ ltac:(apply (T1f _ _ AEFb); cbn; lia)); cbn; lia)); cbn; lia|].
                 split; [apply (T3f _ _ LC2); cbn; lia|].
                 exists rest. split; [exact LR2|]. apply (T3f _ _ EX2);
                   lazymatch goal with |- context [Z.of_nat (cells_size ?cs)] =>
                     let s := eval lazy in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with s end;
                   cbn; lia. }   (*                  the cell size is computed once (lazy), not by cbn over unary 4096 *)
        split. { destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6). exists flags, mode, tail, bufbytes.
                 split; [apply (T3f _ _ ltac:(apply (T2f _ _ ltac:(apply (T1f _ _ F1); cbn; lia)); cbn; lia)); cbn; lia|]. split; [exact F2|].
                 split; [apply (T3f _ _ ltac:(apply (T2f _ _ ltac:(apply (T1f _ _ F3); cbn; lia)); cbn; lia)); cbn; lia| auto]. }
        assert (TB : forall A1 bs, bytes_at psegs m A1 bs -> A <= A1 -> A1 + Z.of_nat (length bs) <= A + cap -> bytes_at psegs m3 A1 bs).
        { intros A1 bs H B1 B2. eapply bytes_at_transport; [| exact MU3| cbn; lia]. eapply bytes_at_transport; [| exact MU2| cbn; lia].
          eapply bytes_at_transport; [exact H| exact MU1| cbn; lia]. }
        split; [apply (TB _ _ PAYB); [lia| rewrite to_bytes_length; unfold zlength in *; lia]|].
        split; [apply (TB _ _ CFGB); [lia| rewrite to_bytes_length, CLEN; unfold zlength in *; lia]|].
        cbn [ac_buf ac_cfg ac_pay ac_sp ac_lo ac_ab ac_lb blk_addr blk_size fst snd]. split; [lia|]. split; [unfold zlength; rewrite CLEN; lia|]. split; [rewrite PLEN; unfold zlength in *; lia|].
        split; [apply (T3f _ _ ltac:(apply (T2f _ _ ltac:(apply (T1f _ _ ERR); cbn; lia)); cbn; lia)); cbn; lia|].
        split; [exact UP3|].
        split. { unfold prelro_cells0, harness_cells, PRELRO_LO, PRELRO_HI in *. intros a Ha. rewrite <- (UR a Ha).
                 transitivity (m2 (wz a)); [apply MU3| transitivity (m1 (wz a)); [apply MU2| apply MU1]]; unfold wz; rewrite unsigned_lit by lia; cbn; lia. }
        split; [exact MI3|]. split; [eapply stk_transport_disjoint; [exact ST2| exact MU3| exact WM3| cbn; lia]|].
        eapply rauxv_ok_frame; [| exact MU3| exact WM3| unfold RAUXV_CELL; constructor; [cbn; lia| constructor; [cbn; lia| constructor]]].
        eapply rauxv_ok_frame; [| exact MU2| exact WM2| unfold RAUXV_CELL; constructor; [cbn; lia| constructor; [cbn; lia| constructor; [cbn; lia| constructor]]]].
        eapply rauxv_ok_frame; [exact AUX| exact MU1| exact WM1| unfold RAUXV_CELL; constructor; [cbn; lia| constructor]]. }
    split.
    { (* spriv *)
      split; [| split; [| split; [| split; [| split]]]].
      - exists scr. apply (T3f _ _ ltac:(apply (T2f _ _ SC); cbn; lia)). cbn. lia.
      - unfold PCONSTS. cbn [ps_af ps_rep]. split; [exact BD3| exact PR3].
      - exists hn. exact HN3.
      - exists line. apply (T3f _ _ ltac:(apply (T2f _ _ LN); cbn; lia)). cbn. lia.
      - exists loc. apply (T3f _ _ ltac:(apply (T2f _ _ LOC); cbn; lia)). cbn. lia.
      - unfold sv_cells. cbn [sv27 sv26 sv25 sv24 sv23 sv22 sv21 sv20 sv19 sv18 sv9 sv8 sv1].
        apply (T3f _ _ ltac:(apply (T2f _ _ SV); cbn; lia)). cbn. lia. }
    split.
    { (* slots_inv *)
      unfold slots_inv, t_pconst. cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed ac_k ac_cfg ac_pay k_prog k_cfg k_repeats k_terse k_step_max]. fold c0.
      split; [exact C0R|]. split; [reflexivity|]. split; [reflexivity|]. split; [symmetry; exact PLEN|]. split; [unfold zlength; rewrite CLEN; lia|].
      split. { unfold cfg_repeats. rewrite land3_mod4 by exact C0R. lia. }
      split; [apply cfg_terse_testbit; exact C0R|]. split; [apply cfg_step_max_shiftl; exact C0R| reflexivity]. }
    split; [reflexivity|].
    split.
    { (* spctx_ok *)
      unfold spctx_ok, pactx_ok. cbn [ac_sp ac_lo ac_ab ac_buf ac_lb ac_cfg ac_pay blk_addr blk_size fst snd k_prog k_cfg k_repeats k_terse k_step_max]. unfold P_TR_FRAME, ARM_STACK_P.
      split. { split; [clear - SP16; Z.div_mod_to_equations; lia|]. split; [exact CE|]. split; [lia|]. split; [lia|]. split; [exact AB47| split; [exact INB| reflexivity]]. }
      split; [lia|]. split; [unfold zlength; rewrite CLEN; lia|]. split; [rewrite PLEN; unfold zlength in *; lia|]. split; [exact CAP|].
      split; [exact FBP|]. split; [exact FBCF|]. split; [pose proof (Z.mod_pos_bound c0 4 ltac:(lia)); lia|].
      rewrite <- cfg_step_max_shiftl by exact C0R. pose proof (cfg_scale2_cases c0 C0R) as CC. unfold cfg_step_max.
      destruct CC as [E|[E|[E|E]]]; rewrite E; [left| right; left| right; right; left| right; right; right]; reflexivity. }
    (* presP *)
    eapply presP_trans; [| eapply presP_trans].
    - eapply (presP_of_munch2 _ st []); cbn [ac_lb ac_lo ac_sp]; [rewrite app_nil_r; exact HP| exact CE| lia| exact MU1| exact WM1|].
      constructor; [left; cbn; lia| constructor].
    - eapply (presP_of_munch2 _ st []); cbn [ac_lb ac_lo ac_sp]; [rewrite app_nil_r; exact HP1| exact CE| lia| exact MU2| exact WM2|].
      unfold PLIB_W_LO, PLIB_W_HI. constructor; [left; cbn; lia|]. constructor; [right; cbn; lia|]. constructor; [right; cbn; lia| constructor].
    - eapply (presP_of_munch2 _ st []); cbn [ac_lb ac_lo ac_sp]; [rewrite app_nil_r; exact HP2| exact CE| lia| exact MU3| exact WM3|].
      unfold PLIB_W_LO, PLIB_W_HI. constructor; [left; cbn; lia|]. constructor; [right; cbn; lia| constructor].
  Qed.

  Lemma frag_T_proof : frag_T_stmtP zstepD zkill_def zkill_inf zser_def zser_inf.
  Proof.
    unfold frag_T_stmtP. intros until bitmap.
    intros HP INB BA FBC LC CAP L0 L6 EBM AEF0 DSLC AUX SAB AB47 ST CE LO ERR UP UR MEMI FRM SO TP SP16 A0 A1 A2 A3. cbv zeta. unfold P_TR_FRAME.
    assert (HPE : PAEF_EXT = AddrP.d_allocinj_ext) by reflexivity. assert (HPB : PAEF_BLOCK = AddrP.d_allocinj_armed) by reflexivity.   (*            Orig r3: lia sees the values *)
    (* context facts *)
    pose proof ATOP_lo as AL. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INB) as (R1 & R2 & R3 & R4 & R5). cbn in R1, R2, R3, R4, R5.
    unfold PTARGET_RUN_STACK in LO.
    set (usp := bv_unsigned sp) in *.
    set (config := hdr_config L content). set (payload := hdr_payload L content). set (c0 := nth 0 config 0).
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. cbn in SPR. fold usp in SPR.
    assert (LEN : length (zbytes content) = length content) by (unfold zbytes; apply length_map).
    assert (CLEN : length config = Z.to_nat L) by (unfold config, hdr_config; rewrite length_firstn, length_skipn; unfold zlength in *; lia).
    assert (PLEN : zlength payload = zlength content - 6 - L) by (unfold payload, hdr_payload, zlength; rewrite length_skipn; unfold zlength in *; lia).
    assert (FBCF : Forall (fun b : Z => 0 <= b < 256) config) by (unfold config, hdr_config; apply Forall_firstn', Forall_skipn'; exact FBC).
    assert (FBP : Forall (fun b : Z => 0 <= b < 256) payload) by (unfold payload, hdr_payload; apply Forall_skipn'; exact FBC).
    assert (C0R : 0 <= c0 < 256).
    { unfold c0. destruct (le_lt_dec (length config) 0) as [LE|LT]; [rewrite nth_overflow by lia; lia| exact (proj1 (Forall_forall _ _) FBCF _ (nth_In _ _ LT))]. }
    (* the config bytes at A + 2, the payload bytes at A + 6 + L *)
    assert (CFGB : bytes_at psegs m (A + 2) (to_bytes config)).
    { unfold config, hdr_config. rewrite to_bytes_firstn, to_bytes_skipn, <- zbytes_to_bytes. apply bytes_at_firstn.
      replace (A + 2) with (A + Z.of_nat 2) by lia. apply bytes_at_skipn; [exact BA| rewrite LEN; unfold zlength in *; lia]. }
    assert (PAYB : bytes_at psegs m (A + 6 + L) (to_bytes payload)).
    { unfold payload, hdr_payload. rewrite to_bytes_skipn, <- zbytes_to_bytes.
      replace (A + 6 + L) with (A + Z.of_nat (Z.to_nat (6 + L))) by lia. apply bytes_at_skipn; [exact BA| rewrite LEN; unfold zlength in *; lia]. }
    destruct AEF0 as (AEFa & AEFb & (el & AEFc) & (ext & LEXT & AEFd)). destruct DSLC as (p1 & p2 & LP1 & LP2 & STC).
    subst a0 a1 a2 a3 tp. rewrite <- (MState.Z_to_bv_bv_unsigned sp). fold usp.
    unfold wz, ptarget_run_entry. change (addr! (AddrP.f_target_alloc_init + 0x18)) with P_TARGET_RUN.
    (* T0: prologue to                 's entry *)
    eapply (tr_T0 _ usp lo (A + 2) L (A + 6 + L) (zlength content - 6 - L) (to_bytes config) m FR fc);
      [lia| lia| exact SP16| exact ST| lia| lia| unfold zlength in *; lia| lia| unfold zlength in *; lia| unfold zlength in *; lia
      | unfold u8ro; exact CFGB| rewrite to_bytes_length, CLEN; lia| left; unfold zlength in *; lia| exact MEMI|].
    intros m1 scr zs hn pr line vjunk loc y12 ZL SC BD HN LN VJ LOC SV ST1 PB1 MU1 WM1 MI1.
    unfold PAEF_BLOCK, PAEF_EXT, PDSL_STATICS, RERRNO, RATP, P_ALLOCINJ_EXTEND, P_T1_ENTRY in *.
    assert (HPS' : PDSL_STATICS = AddrP.d_dsl_alloc_armed) by reflexivity. assert (HPE' : PAEF_EXT = AddrP.d_allocinj_ext) by reflexivity.
    assert (HPB' : PAEF_BLOCK = AddrP.d_allocinj_armed) by reflexivity.   (*            Orig r7: after the blanket unfold, for the terms written later *)
    (* what survives the prologue's frame writes *)
    assert (T1f : forall A1 cs, rw_cells psegs m A1 cs -> A1 + Z.of_nat (cells_size cs) <= usp - 1328 \/ usp <= A1 -> rw_cells psegs m1 A1 cs).
    { intros A1 cs H D. eapply rw_cells_transport; [exact H| exact MU1| exact WM1| cbn; lia]. }
    assert (AEFc1 : rw_cells psegs m1 (PAEF_BLOCK + 16) [C8 el]) by (apply (T1f _ _ AEFc); cbn; lia).
    (*               (P_S01_T split): the cell size computed once (lazy), not by cbn over unary 4096 (2.3 s) *)
    assert (AEFd1 : rw_cells psegs m1 PAEF_EXT [CB 4096 ext])
      by (apply (T1f _ _ AEFd);
          lazymatch goal with |- context [Z.of_nat (cells_size ?cs)] =>
            let s := eval lazy in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with s end;
          lia).
    (*                   two cases *)
    assert (EXT : evt psegs (fun ms2 => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m2 : word -> option byte),
        ms2 = MS (mkR (Z_to_bv 64 (addr! (AddrP.f_target_run + 0xa0))) (Z_to_bv 64 (usp - 1328)) gp (Z_to_bv 64 RMallocRep.RATP) t0' t1' t2'
                       (Z_to_bv 64 (t0_c0 L (to_bytes config))) (Z_to_bv 64 (Z.shiftr (t0_c0 L (to_bytes config)) 2)) a0' a1' a2' a3' a4' a5' a6' a7'
                       s2 s3 s4 s5 (Z_to_bv 64 (A + 2)) s7 s8 s9 (Z_to_bv 64 L) s11 t3' t4' t5' t6')
                 FR (Z_to_bv 64 (addr! (AddrP.f_target_run + 0xa0))) fc None m2 (seg_rom psegs)
        /\ munch [(usp - 1328 - ALLOCINJ_EXTEND_DEPTH, usp - 1328); (PAEF_EXT, PAEF_EXT + 4096); (PAEF_BLOCK + 16, PAEF_BLOCK + 24)] m1 m2 /\ wmono psegs m1 m2 /\ mem_inv psegs m2
        /\ stk psegs m2 lo (usp - 1328)
        /\ rw_cells psegs m2 (PAEF_BLOCK + 16) [C8 (Z_to_bv 64 (zlength (sched_ext config)))]
        /\ (exists rest, length rest = (4096 - length (sched_ext config))%nat /\ rw_cells psegs m2 PAEF_EXT [CB 4096 (map (Z_to_bv 8) (sched_ext config) ++ rest)]))
      (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_target_run + 0xa0))) (Z_to_bv 64 (usp - 1328)) gp (Z_to_bv 64 RMallocRep.RATP) t0 t1 t2
               (Z_to_bv 64 (t0_c0 L (to_bytes config))) (Z_to_bv 64 (Z.shiftr (t0_c0 L (to_bytes config)) 2))
               (Z_to_bv 64 (if L <? 3 then 0 else A + 2 + 2)) (Z_to_bv 64 (if L <? 3 then 0 else L - 2)) y12 (Z_to_bv 64 (zlength content - 6 - L)) a4 a5 a6 a7
               s2 s3 s4 s5 (Z_to_bv 64 (A + 2)) s7 s8 s9 (Z_to_bv 64 L) s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 AddrP.f_tramp_alloc_extend) fc None m1 (seg_rom psegs))).
    { exact (frag_T_ext sp gp t0 t1 t2 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s11 t3 t4 t5 t6 FR fc A cap L content AB lo FBC LC CAP L0 L6 el ext LEXT usp eq_refl SAB AB47 CE LO SP16 HPE HPB AL R1 R2 R3 R4 R5 config eq_refl SPR LEN CLEN FBCF m1 y12 ST1 PB1 MI1 HPS' HPE' HPB' AEFc1 AEFd1). }
    exact (frag_T_tail ra sp gp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m st LB p A cap L content AB lo errv bitmap HP INB FBC LC CAP L0 L6 EBM AEFa AEFb p1 p2 LP1 LP2 STC AUX usp eq_refl SAB AB47 CE LO ERR UP UR FRM SO SP16 HPE HPB AL R1 R2 R3 R4 R5 config eq_refl payload eq_refl c0 eq_refl SPR LEN CLEN PLEN FBCF FBP C0R CFGB PAYB m1 scr zs hn pr line vjunk loc y12 ZL SC BD HN LN VJ LOC SV MU1 WM1 HPS' HPE' HPB' T1f EXT).
  Qed.
End FrT.
