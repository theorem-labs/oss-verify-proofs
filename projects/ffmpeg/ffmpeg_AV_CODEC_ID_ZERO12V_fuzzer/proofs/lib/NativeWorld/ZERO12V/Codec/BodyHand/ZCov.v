(* SCRATCH (runs/zero12v-body, job zero12v-body / B142; rule 9).  ZERO12V: the preparations between engine runs and the
   boolean covers of every transition of the loop nest (computation only).
     dropX     forget the plane extents and the packet data (latch -> GOT_ST).  Each preparation ADDS facts to a leaf;
   their soundness (that the added facts hold) is the hand-proof obligation of that transition (ZStep, open):
     addQ Q    the target state's seeded conditions and windows, instantiated by the cover's renaming;
     rowl      a row start (s10 = line end also becomes a fresh atom KE) (first row after CLD2, or a latch -> next row): the row pointers computed with mul and mulw
               (equal since 0 <= Li * line < 2^31) become fresh atoms KY, KU, KV;
     memret ra the state after a memcpy call (YN3b.src0_memcpy): pc := ra, the memcpy clobber set havocked with
               fresh atoms from k, memory regions unchanged (the copy lands inside a plane extent, which carries no
               contents). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBWin ExtBLoop.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import EngBase LibEntry ExtBBridge.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZEng.
Import ListNotations.
Open Scope Z_scope.

Definition KY : nat := 401. Definition KU : nat := 402. Definition KV : nat := 403. Definition KE : nat := 404.
Definition base_ps : list nat :=
  [AY; YEND; AU; UEND; AV; VEND; PKT; PEND] ++ map rA [2; 3; 4; 8; 9; 18; 19; 20; 24]%nat
  ++ seq 61 13 ++ [aH; 82; 83; 84; 85; 86; 87; aSZ]%nat ++ seq 100 32.
Definition ren_of (ps : list nat) (extra : ren) (Q L : bx) : ren :=
  mk_ren_l ps (ss_regs (bss Q)) (ss_regs (bss L)) (mk_ren_l ps (ss_fregs (bss Q)) (ss_fregs (bss L)) extra).
Definition opt_pair (o : option lin * option lin) : list (lin * lin) :=
  match o with (Some a, Some b) => [(a, b)] | _ => [] end.
(* add the target's conditions and windows, instantiated by the renaming r, plus extra atom facts A *)
Definition addQ (A : list (nat * afact)) (Q : bx) (L : bx) : bx :=
  let r := ren_of base_ps [] Q L in let ss := bss L in let G := ss_facts ss in
  let F := lf_all G (xs_le (bxx L)) in
  let cs := map (fun c => mkAC (ac_c c) (subst r (ac_a c)) (subst r (ac_b c))) (f_conds (ss_facts (bss Q))) in
  let le := flat_map (fun p => opt_pair (lsubst G F r (fst p), lsubst G F r (snd p))) (xs_le (bxx Q)) in
  BX (SX (mkSST (ss_pc ss) (ss_regs ss) (ss_fregs ss) (ss_mem ss) (ss_resv ss)
            (mkFacts (A ++ f_atoms G) (cs ++ f_conds G) (f_alias G))) (XS (xs_rs (bxx L)) (xs_le (bxx L) ++ le)))
     (bx_d L) (bx_w L) (bx_n L) (bx_fl L).
Definition rowl (L : bx) : bx :=
  set_regB (set_regB (set_regB (set_regB (set_regB (set_regB (set_regB L 10 (SOff KY 0)) 15 (SOff KY 0))
    13 (SOff KU 0)) 22 (SOff KU 0)) 14 (SOff KV 0)) 21 (SOff KV 0)) 26 (SOff KE 0).
Definition MCLOB : list nat := [5; 6; 7; 11; 12; 13; 14; 15; 16; 17; 28]%nat.
Definition memret (ra : Z) (k : nat) (L : bx) : bx :=
  let ss := bss L in
  BX (SX (mkSST ra (fold_left (fun rs (p : nat * nat) => sr_upd rs (fst p) (SOff (k + snd p) 0)) (combine MCLOB (seq 0 11)) (ss_regs ss))
            (ss_fregs ss) (ss_mem ss) None (ss_facts ss)) (bxx L)) (bx_d L) (bx_w L) (bx_n L) (bx_fl L).
Definition cov (prep : bx -> bx) (Q L : bx) : bool := let L' := prep L in bcovers base_ps (ren_of base_ps [] Q L') Q L'.
Definition rowA : list (nat * afact) := [(KY, PTR); (KU, PTR); (KV, PTR); (KE, PTR)].
Definition stepA : list (nat * afact) := [(aX, mkAF 0 (2 ^ 21 - 6) 0); (aD, mkAF 7 (2 ^ 21) 0); (aYp, mkAF 4096 (2 ^ 47 - 12) 0); (aUp, mkAF 4096 (2 ^ 47 - 6) 0); (aVp, mkAF 4096 (2 ^ 47 - 6) 0); (aS, mkAF 4096 (2 ^ 47 - 16) 0)].
Definition latA : list (nat * afact) := [(aL, mkAF 0 (2 ^ 21 - 1) 0); (aE, mkAF 4096 (2 ^ 47) 0)].

Section c. Context {fx : FPState}.
Definition cldL : bx := nth 0 cld2Leaves pro_inv.
Definition c_first_f : bool := cov (fun L => addQ rowA gf_st (rowl L)) gf_st cldL.
Definition c_first_t (k : nat) : bool := cov (fun L => addQ rowA (gt_st k) (rowl L)) (gt_st k) cldL.
Definition c_next_f : bool := cov (addQ stepA gf_st) gf_st (nth 0 gfLeaves pro_inv).
Definition c_next_t (k : nat) : bool := cov (addQ stepA (gt_st k)) (gt_st k) (nth 0 gfLeaves pro_inv).
Definition c_gf_latch : bool := cov (fun L => L) latch_st (nth 1 gfLeaves pro_inv).
Definition c_y (l : list bx) : bool := cov (memret YRET 410) yret_st (nth 0 l pro_inv).
Definition c_u : bool := cov (memret URET 410) uret_st (nth 0 yretLeaves pro_inv).
Definition c_v : bool := cov (memret LATCH 410) latch_st (nth 0 uretLeaves pro_inv).
Definition c_row_f : bool := cov (fun L => addQ (rowA ++ latA) gf_st (rowl L)) gf_st (nth 1 latchLeaves pro_inv).
Definition c_row_t (k : nat) : bool := cov (fun L => addQ (rowA ++ latA) (gt_st k) (rowl L)) (gt_st k) (nth 1 latchLeaves pro_inv).
Definition dropX (L : bx) : bx := BX (SX (bss L) (XS [] (xs_le (bxx L)))) [] [] [] (bx_fl L).
Definition c_got : bool := cov dropX got_inv (nth 0 latchLeaves pro_inv).
End c.
(* every leaf of every loop-nest run is covered (entry, buffer-call, error-return and epilogue leaves are call
   sites / RET, handled by the bridges; memcpy leaves through memret, i.e. the memcpy call-site obligation) *)
Section ok. Context {fx : FPState}.
Lemma leaf_counts : map (@length bx) [cld2Leaves; gfLeaves; gt0Leaves; gt1Leaves; gt2Leaves; gt3Leaves; gt4Leaves;
  yretLeaves; uretLeaves; latchLeaves] = [1; 2; 1; 1; 1; 1; 1; 1; 1; 2]%nat.
Proof. vm_compute. reflexivity. Qed.
Lemma covs_ok : c_first_f = true /\ forallb c_first_t [0;1;2;3;4]%nat = true /\ c_next_f = true /\
  forallb c_next_t [0;1;2;3;4]%nat = true /\ c_gf_latch = true /\
  forallb c_y [gt0Leaves; gt1Leaves; gt2Leaves; gt3Leaves; gt4Leaves] = true /\ c_u = true /\ c_v = true /\
  c_row_f = true /\ forallb c_row_t [0;1;2;3;4]%nat = true /\ c_got = true.
Proof. vm_compute. repeat split. Qed.
End ok.
