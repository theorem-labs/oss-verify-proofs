(*                        (row A_S01_T,    ;           's relabel/e11 base,       ): THE r2 ASan
   D17b/DUA/Tr2/Sp/A_tr_T1.v. The 11-15 walk (header below) REWRITTEN FOR THE r2 CODE, target_run+0x80 .. +0x2dc:
     +0x80 mv s5,a0 ; j ; mv s9,s5 ; bnez s5 (the fake frame came) ; +0xb0 sd s9,560(s1) ; the header (lui/auipc/auipc,
     addiw/addi/addi, three sd) ; srli s7,s9,3 ; li s3,-14 ; li s2,-8 ; li a0,-15 ; ld s8,456(s1) (SHB, frame word 57) ;
     add s7,s7,s8 ; 60 sb on the shadow bytes 0 .. 59 ; addi s10,s7,60 ; li a1,81 ; mv a0,s10 ;
     +0x1ec jal __asan_set_shadow_f8 ; 40 sb ; li a0,-13 ; 15 sb (bytes 141 .. 195) ; li a1,81 ; mv a0,s10 ;
     +0x2d8 jal __asan_set_shadow_00 ; the end is its return, target_run+0x2dc (11-15: its own +0x2d8 label).
   WHAT DIFFERS FROM 11-15: the entry state is r2 A_tr_T0's continuation after __asan_stack_malloc_5 (ASpKitX
   smallocA_spec): s4 = config_len, s6 = cfgA (11-15 s9 / s4); Fr lands in s5 AND s9; SHB is reloaded into s8 from
   frame word 57 (premise nth 57 ws = SHB; 11-15: s8 held it); V's shadow address is in s10 (11-15 s6); the walk writes
   ONE frame word, 70 (560) := Fr (11-15 also 5 and 7). The continuation keeps words 43, 44 (payA, PL), 57 (SHB).
              the two shadow-store blocks are the lemmas A_tr_T1_hd / A_tr_T1_tl (StepF.mem_after_store_fast, five
   stores per sentence;                    k3/k4: 2.1 s u -> 0.24 s per store). *)
(* s5,           , WITH ArmStmtA r4 (the conjunct `ac_sp F - 32 <= al_top`;             's ruling (A) on my note
   -2336): THE REAL FRAME's FOOTPRINT HERE IS 672 BYTES (`rng RNG S1 672`) WHERE THE EDITION BEFORE HAD 704: the frame's
   last 32 bytes can lie above al_top, and fpA's first clause gives no more. 1 place(s); nothing else differs
   from the edition before (                                ). By                                *)
(* s5 (      ,                 ),            (G2, the ASan ORIGINAL image): Orig/ OWNER EDITION r0 DRAFT of
                 , WRITTEN ANEW FOR THE ORIGINAL's CODE (the mover's twin          is the patched walk at moved
   addresses). NOT BUILT AT THIS LINE: written against the listing while my trial tree lacked the set-shadow call kit
   (ASpKitX);           's method and tactics as in the patched text.
   target_run's prologue on the ORIGINAL ASan image, part 2: from __asan_stack_malloc_5's return ([a1115],
   a0 = the fresh fake frame Fr) to __asan_set_shadow_00's return ([a1115], target_run + 0x2d8)
   (listing                                           , lines       ..      ):
     j ; mv s5,a0 ; sd a0,56(s1) ; bnez a0 (the frame came) ; sd s5,560(s1) ; lui a0 ; auipc a1 ; auipc a2 ;
     srl s7,s5,3 ; li s3,-14 ; li s2,-8 ; addw a0 ; add a1 ; add a2 ; the three header words ; li a0,-15 ;
     add s7,s7,s8 ; 60 sb on the shadow bytes 0 .. 59 (4 .. 7, then 0 .. 3, then 8 .. 59) ; add s6,s7,60 ;
     li a1,81 ; mv a0,s6 ; jal __asan_set_shadow_f8 ; 40 sb, li a0,-13, 15 sb on the shadow bytes 141 .. 195 ;
     li a1,81 ; sd s6,40(s1) ; mv a0,s6 ; jal __asan_set_shadow_00.
   WHAT IT LEAVES: the frame words 7 (56) and 70 (560) := Fr, 5 (40) := the shadow address of V; the fake frame's
   header (magic, descriptor, pc); its shadow: f1 x4 (ASpFrame.fksh_hd_cells), the arms' locals out of scope
   (ArmStmtA.fkloc_shcells at + 4), V's 81 bytes zero (the set_shadow_00 fact), f2 x17 / f8 x30 / f3 x8
   (ASpFrame.fksh_tl_cells at + 141). Registers: s5 = Fr, s6 = the shadow address of V, s7 = the frame's shadow
   address; s2, s3 hold the two shadow codes and are overwritten at once after. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a CalleeSF6a AsanSetShF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA ASpKitX A_tr_T0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition A_TR_T1END : Z := AddrA.f_target_run + 0x2dc.

Local Notation z8 v := (Z_to_bv 8 v).
Local Notation fkloc_shcells := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.fkloc_shcells.

(** a cell fact carried across a munch window it misses *)
Local Ltac carry MUx WMx H :=
  lazymatch type of MUx with munch ?W ?m0 ?m1 =>
    apply (rw_cells_transport psegs W m0 m1 _ _) in H;
    [| exact MUx| exact WMx| cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; repeat split;
                            try exact I; lia] end.

(** the frame's 256 zero shadow bytes in the layout the prologue writes: 60 bytes (f1 x 4 and the locals' 56), V's
    81, the 55 redzone / line bytes, the rest *)
Lemma frame_shadow_cellsO : forall m F, 0 <= F -> F mod 8 = 0 -> F + 2048 <= 2 ^ 47 ->
  shz0 psegs m F 2048 -> shw psegs m F 2048 ->
  rw_cells psegs m (shadow_of F)
    (repeat (C1 (z8 0)) 60 ++ [CB 81 (repeat (z8 0) 81)] ++ repeat (C1 (z8 0)) 55 ++ [CB 60 (repeat (z8 0) 60)]).
Proof.
  intros m F F0 F8 FH SZ SW.
  assert (N : nshz F 2048 = 256%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. apply Nat2Z.inj. rewrite Z2Nat.id
      by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
  unfold shz0, u8ro, shw in *. rewrite N in SZ, SW.
  split; [split|].
  - vm_compute. repeat split; first [exact I | reflexivity].
  - replace (cells_bytes _) with (repeat (z8 0) 256) by (vm_compute; reflexivity). exact SZ.
  - replace (Z.of_nat (cells_size _)) with (Z.of_nat 256) by (vm_compute; reflexivity). exact SW.
Qed.

Lemma z8_eqT : forall a b, a mod 256 = b mod 256 -> z8 a = z8 b.
Proof.
  intros a b E. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256. exact E.
Qed.

(** a byte block above the image is mapped *)
Lemma rw_cells_cb_mapped : forall m A n bs, rw_cells psegs m A [CB n bs] -> AddrA.img_hi <= A ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped m A (Z.of_nat n).
Proof.
  intros m A n bs [[W (B0 & B1 & B)] _] HI x Hx.
  cbn [cells_wf cell_wf] in W. destruct W as [LW _].
  cbn [cells_bytes cbytes] in B1, B. rewrite app_nil_r in B1, B.
  pose proof (bv_unsigned_in_range 64 x) as XR.
  assert (Hi : (Z.to_nat (bv_unsigned x - A) < length bs)%nat) by lia.
  pose proof (B _ Hi) as E. rewrite Z2Nat.id in E by lia.
  replace (A + (bv_unsigned x - A)) with (bv_unsigned x) in E by lia.
  unfold wa in E. rewrite (Z_to_bv_bv_unsigned x) in E. rewrite ref_mrd_overlay in E by lia.
  destruct (nth_error bs (Z.to_nat (bv_unsigned x - A))) eqn:EN; [| apply nth_error_None in EN; lia].
  rewrite E. discriminate.
Qed.

Section TrT1.
Context {rc : runConstT}.

(** the 60 sb on the fake frame's shadow bytes 0 .. 59 (target_run+0xf0 .. +0x1dc): the left redzone f1 x4 and the arms'
    locals (ASpFrame.fksh_hd_cells, ArmStmtA.fkloc_shcells); no register changes *)
Lemma A_tr_T1_hd : forall (RNG : footprint) (Q : machine_state -> Prop) (Fr : Z) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  2147450880 <= shadow_of Fr -> shadow_of Fr + 256 <= 2^47 ->
  rw_cells psegs m (shadow_of Fr) (repeat (C1 (z8 0)) 60) ->
  mem_inv psegs m -> rng RNG (shadow_of Fr) 256 ->
  (forall m' : word -> option byte,
     rw_cells psegs m' (shadow_of Fr) fksh_hd_cells -> rw_cells psegs m' (shadow_of Fr + 4) fkloc_shcells ->
     munch [(shadow_of Fr, shadow_of Fr + 60)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     ExecF.evtF psegs RNG Q
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-15)) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (-8)) (Z_to_bv 64 (-14))
                s4 s5 s6 (Z_to_bv 64 (shadow_of Fr)) s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrA.f_target_run + 0x1e0)) fc None m' (seg_rom psegs))) ->
  ExecF.evtF psegs RNG Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-15)) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (-8)) (Z_to_bv 64 (-14))
             s4 s5 s6 (Z_to_bv 64 (shadow_of Fr)) s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (AddrA.f_target_run + 0xf0)) fc None m (seg_rom psegs)).
Proof.
  intros until t6. intros SB0 SB1 SHA MI RFRS K.
  cbn [repeat] in SHA.
  pose proof (munch_refl [(shadow_of Fr, shadow_of Fr + 60)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 5 (zstep; try rewrite le1_Z; try mem_after_store_fast).
  do 5 (zstep; try rewrite le1_Z; try mem_after_store_fast).
  do 5 (zstep; try rewrite le1_Z; try mem_after_store_fast).
  do 5 (zstep; try rewrite le1_Z; try mem_after_store_fast).
  do 5 (zstep; try rewrite le1_Z; try mem_after_store_fast).
  do 5 (zstep; try rewrite le1_Z; try mem_after_store_fast).
  do 5 (zstep; try rewrite le1_Z; try mem_after_store_fast).
  do 5 (zstep; try rewrite le1_Z; try mem_after_store_fast).
  do 5 (zstep; try rewrite le1_Z; try mem_after_store_fast).
  do 5 (zstep; try rewrite le1_Z; try mem_after_store_fast).
  do 5 (zstep; try rewrite le1_Z; try mem_after_store_fast).
  do 5 (zstep; try rewrite le1_Z; try mem_after_store_fast).
  (* the 60 cells as the left redzone (4) and the locals (56); the stored f1 (li's -15) as 241 *)
  pose proof (rw_cells_takeT _ _ _ 4 SHA) as SHAh. pose proof (rw_cells_skipT _ _ _ 4 SHA) as SHAl.
  cbn [firstn skipn cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in SHAh, SHAl.
  replace (z8 (-15)) with (z8 241) in SHAh by (apply z8_eqT; reflexivity).
  eapply K; [| | exact MU| exact WM| eassumption];
    cbn [map repeat app fksh_hd_cells fksh_hd_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.fkloc_shcells
         OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.A_FKLOC_SHPAT]; eassumption.
Qed.

(** 40 sb ; li a0,-13 ; 15 sb on the fake frame's shadow bytes 141 .. 195 (target_run+0x1f0 .. +0x2cc): the redzones
    around V and the line (ASpFrame.fksh_tl_cells); a0 := -13 *)
Lemma A_tr_T1_tl : forall (RNG : footprint) (Q : machine_state -> Prop) (Fr : Z) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  2147450880 <= shadow_of Fr -> shadow_of Fr + 256 <= 2^47 ->
  rw_cells psegs m (shadow_of Fr + 141) (repeat (C1 (z8 0)) 55) ->
  mem_inv psegs m -> rng RNG (shadow_of Fr) 256 ->
  (forall m' : word -> option byte,
     rw_cells psegs m' (shadow_of Fr + 141) fksh_tl_cells ->
     munch [(shadow_of Fr + 141, shadow_of Fr + 196)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     ExecF.evtF psegs RNG Q
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-13)) a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (-8)) (Z_to_bv 64 (-14))
                s4 s5 s6 (Z_to_bv 64 (shadow_of Fr)) s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrA.f_target_run + 0x2d0)) fc None m' (seg_rom psegs))) ->
  ExecF.evtF psegs RNG Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (-8)) (Z_to_bv 64 (-14))
             s4 s5 s6 (Z_to_bv 64 (shadow_of Fr)) s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (AddrA.f_target_run + 0x1f0)) fc None m (seg_rom psegs)).
Proof.
  intros until t6. intros SB0 SB1 SHR MI RFRS K.
  cbn [repeat] in SHR.
  pose proof (munch_refl [(shadow_of Fr + 141, shadow_of Fr + 196)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 5 (zstep; try rewrite le1_Z; try mem_after_store_fast).
  do 5 (zstep; try rewrite le1_Z; try mem_after_store_fast).
  do 5 (zstep; try rewrite le1_Z; try mem_after_store_fast).
  do 5 (zstep; try rewrite le1_Z; try mem_after_store_fast).
  do 5 (zstep; try rewrite le1_Z; try mem_after_store_fast).
  do 5 (zstep; try rewrite le1_Z; try mem_after_store_fast).
  do 5 (zstep; try rewrite le1_Z; try mem_after_store_fast).
  do 5 (zstep; try rewrite le1_Z; try mem_after_store_fast).
  zstep.
  do 5 (zstep; try rewrite le1_Z; try mem_after_store_fast).
  do 5 (zstep; try rewrite le1_Z; try mem_after_store_fast).
  do 5 (zstep; try rewrite le1_Z; try mem_after_store_fast).
  (* the stored bytes (li's sign-extended immediates) as the shadow codes of ASpFrame's list *)
  replace (z8 (-14)) with (z8 242) in SHR by (apply z8_eqT; reflexivity).
  replace (z8 (-8)) with (z8 248) in SHR by (apply z8_eqT; reflexivity).
  replace (z8 (-13)) with (z8 243) in SHR by (apply z8_eqT; reflexivity).
  eapply K; [| exact MU| exact WM| eassumption];
    cbn [map repeat app fksh_tl_cells fksh_tl_bytes]; eassumption.
Qed.

(** r2: from __asan_stack_malloc_5's return (target_run+0x80, a0 = the fresh fake frame Fr) to __asan_set_shadow_00's
    return (target_run+0x2dc) *)
Lemma A_tr_T1 : forall (RNG : footprint) (Q : machine_state -> Prop) (SPE S1 Fr cfgA Lc : Z) (fl : Z) (j0 j1 j2 : word)
    (junk : list byte) (ws : list Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (gp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  ATOP + 8192 <= S1 -> S1 + 704 <= SPE -> SPE <= 2^47 -> S1 mod 32 = 0 ->
  AddrA.img_hi <= Fr -> Fr mod 64 = 0 -> Fr + 2048 <= ATOP ->
  (Fr + 2048 <= shadow_of Fr \/ shadow_of S1 <= Fr) ->
  rw_cells psegs m Fr [C8 j0; C8 j1; C8 j2; CB 2016 junk; C8 (Z_to_bv 64 fl)] ->
  shz0 psegs m Fr 2048 -> shw psegs m Fr 2048 ->
  length ws = 75%nat -> rw_cells psegs m S1 (zcells ws) -> nth 57 ws 0 = SHB ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.rt_real_memset m -> mem_inv psegs m ->
  rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) -> rng RNG Fr 2048 -> rng RNG (shadow_of Fr) 256 -> rng RNG S1 672 ->
  (forall (m' : word -> option byte) (ws' : list Z)
          (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' s2' s3' t3' t4' t5' t6' : word),
     length ws' = 75%nat ->
     nth 70 ws' 0 = Fr -> nth 57 ws' 0 = SHB ->
     nth 43 ws' 0 = nth 43 ws 0 -> nth 44 ws' 0 = nth 44 ws 0 ->
     rw_cells psegs m' S1 (zcells ws') ->
     rw_cells psegs m' Fr [C8 (Z_to_bv 64 A_TR_MAGIC); C8 (Z_to_bv 64 A_TR_DESC); C8 (Z_to_bv 64 A_TARGET_RUN); CB 2016 junk;
                           C8 (Z_to_bv 64 fl)] ->
     rw_cells psegs m' (shadow_of Fr) fksh_hd_cells ->
     rw_cells psegs m' (shadow_of Fr + 4) fkloc_shcells ->
     rw_cells psegs m' (shadow_of Fr + A_FKSH_TL) fksh_tl_cells ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemFill.filled m' (shadow_of Fr + 60) (shadow_of Fr + 60 + 81)
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemFill.ms_bb 0) ->
     munch [(S1, S1 + 600); (Fr, Fr + 2048); (shadow_of Fr, shadow_of Fr + 256)] m m' -> wmono psegs m m' ->
     mem_inv psegs m' ->
     ExecF.evtF psegs RNG Q
       (MS (mkR (Z_to_bv 64 A_TR_T1END) (Z_to_bv 64 S1) gp (Z_to_bv 64 RATP_A) t0' t1' t2' (Z_to_bv 64 SPE) (Z_to_bv 64 S1)
                (Z_to_bv 64 (shadow_of Fr + 60)) a1' a2' a3' a4' a5' a6' a7' s2' s3' (Z_to_bv 64 Lc) (Z_to_bv 64 Fr)
                (Z_to_bv 64 cfgA) (Z_to_bv 64 (shadow_of Fr)) (Z_to_bv 64 SHB) (Z_to_bv 64 Fr) (Z_to_bv 64 (shadow_of Fr + 60))
                s11 t3' t4' t5' t6')
           F (Z_to_bv 64 A_TR_T1END) fc None m' (seg_rom psegs))) ->
  ExecF.evtF psegs RNG Q
    (MS (mkR (Z_to_bv 64 A_TR_SM5RA) (Z_to_bv 64 S1) gp (Z_to_bv 64 RATP_A) t0 t1 t2 (Z_to_bv 64 SPE) (Z_to_bv 64 S1)
             (Z_to_bv 64 Fr) a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 Lc) s5 (Z_to_bv 64 cfgA) s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (Z_to_bv 64 A_TR_SM5RA) fc None m (seg_rom psegs)).
Proof.
  intros until t6. intros AS1 S1E SPE47 S132 F0 F64 FT FSEP FRC SZF SWF LW FWS W57 RTM MI RIMG RFR RFRS RS1 K.
  unfold A_TR_SM5RA, A_TR_T1END, A_FKSH_TL in *.
  pose proof (@ATOP_lo rc) as AL.
  pose proof (frame_shadow_cellsO m Fr ltac:(lia) ltac:(Z.div_mod_to_equations; lia) ltac:(lia) SZF SWF) as SHC.
  cbn [app repeat] in SHC.
  (* the 75 frame words, each as its own cell; word 57 is the shadow base *)
  rewrite (zs_nth_eta ws) in FWS. rewrite LW in FWS. unfold zcells in FWS. cbn [seq map] in FWS.
  rewrite W57 in FWS.
  pose proof (munch_refl [(S1, S1 + 600); (Fr, Fr + 2048); (shadow_of Fr, shadow_of Fr + 256)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  lazymatch type of RTM with ?T => change (id T) in RTM end.
  (* the shadow cells against the header and frame-word stores: carried by MUh *)
  pose proof (munch_refl [(S1, S1 + 600); (Fr, Fr + 24)] m) as MUh.
  lazymatch type of SHC with ?T => change (id T) in SHC end.
  (* the shadow window against the frame, the frame words and the stack, as lia sees them *)
  assert (SHB0 : 2147450880 <= shadow_of Fr) by (unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (SHS1 : shadow_of Fr + 256 <= shadow_of S1 /\ shadow_of S1 + 1 <= S1)
    by (unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  assert (SB1 : shadow_of Fr + 256 <= 2^47) by lia.
  clear S132 F64.
  (* mv s5,a0 ; j ; mv s9,s5 ; bnez s5 (the frame is not NULL) *)
  zstep. zstep. zstep. zstep.
  brF_t KB.
  (* sd s9,560(s1) *)
  zstep.
  (*      speed: the 75 frame words out of the three header stores' way (each store would carry them), carried once
     across the header window [Fr, Fr + 24) before ld s8,456(s1) reads word 57 *)
  lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mk _) =>
    pose proof (munch_refl [(Fr, Fr + 24)] mk) as MUf; pose proof (wmono_refl psegs mk) as WMf end.
  lazymatch type of FWS with ?T => change (id T) in FWS end.
  (* lui a0 ; auipc a1 ; auipc a2 ; srli s7,s9,3 ; li s3,-14 ; li s2,-8 ; addiw a0 ; addi a1 ; addi a2 ;
     the three header words ; li a0,-15 *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  unfold id in FWS. carry MUf WMf FWS. clear MUf WMf.
  (* ld s8,456(s1) ; add s7,s7,s8 *)
  zstep. zstep.
  change (Z.shiftr Fr 3 + SHB) with (shadow_of Fr).
  unfold id in SHC.
  carry MUh WM SHC.
  clear MUh.
  (* the shadow cells in four facts: bytes 0 .. 59, V's 81, bytes 141 .. 195, the rest *)
  pose proof (rw_cells_takeT _ _ _ 60 SHC) as SHA.
  pose proof (rw_cells_takeT _ _ _ 1 (rw_cells_skipT _ _ _ 60 SHC)) as SHV.
  pose proof (rw_cells_takeT _ _ _ 55 (rw_cells_skipT _ _ _ 61 SHC)) as SHR.
  pose proof (rw_cells_skipT _ _ _ 116 SHC) as SHT.
  clear SHC.
  cbn [firstn skipn cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in SHA, SHV, SHR, SHT.
  try change (Z.of_nat 60) with 60 in SHV. try change (Z.of_nat 141) with 141 in SHR. try change (Z.of_nat 196) with 196 in SHT.
  (* the 60 sb on the shadow bytes 0 .. 59: A_tr_T1_hd *)
  eapply (A_tr_T1_hd RNG Q Fr); [exact SHB0| exact SB1| exact SHA| eassumption| exact RFRS|].
  intros mA SHAh SHAl MU1 WM1 MI1. clear SHA.
  (* zstep / call drop cell facts over FOLDED lists: the two as concrete cells (K folds them back at the end) *)
  cbn [map repeat app fksh_hd_cells fksh_hd_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.fkloc_shcells
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.A_FKLOC_SHPAT] in SHAh, SHAl.
  carry MU1 WM1 SHV. carry MU1 WM1 SHR. carry MU1 WM1 SHT. carry MU1 WM1 FWS. carry MU1 WM1 FRC.
  lazymatch type of MU1 with munch _ ?mk0 ?mk1 =>
    assert (MUw : munch [(S1, S1 + 600); (Fr, Fr + 2048); (shadow_of Fr, shadow_of Fr + 256)] mk0 mk1)
      by (eapply munch_weaken; [| exact MU1]; unfold sub_fp; cbn [outside]; intros; lia) end.
  pose proof (munch_trans _ _ _ _ MU MUw) as MU2. pose proof (wmono_trans _ _ _ _ WM WM1) as WM2.
  clear MU WM MU1 WM1 MUw MI. rename MU2 into MU. rename WM2 into WM. rename MI1 into MI.
  (* addi s10,s7,60 ; li a1,81 ; mv a0,s10 ; jal __asan_set_shadow_f8 *)
  zstep. zstep. zstep. zstep.
  lazymatch type of MU with munch ?W ?m0 ?m1 =>
    assert (RTMk : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.rt_real_memset m1) end.
  { pose proof RTM as RTMc. unfold id in RTMc. destruct RTMc as [RT1 RT2].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.rt_real_memset in *.
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in RT1, RT2 |- *.
    split.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.cell_munchA; [exact MU| | | | exact RT1].
      + cbn [disjoint_from Z.of_nat Pos.of_succ_nat Pos.succ]. repeat split; try exact I; lia.
      + cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. lia.
      + cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. lia.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.cell_munchA; [exact MU| | | | exact RT2].
      + cbn [disjoint_from Z.of_nat Pos.of_succ_nat Pos.succ]. repeat split; try exact I; lia.
      + cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. lia.
      + cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. lia. }
  call (setshA_spec _ _ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.AsanSetShF6a.set_shadow_f8_run6aF RNG
          _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ (shadow_of Fr + 60) 81).
  all: lazymatch goal with
       | |- _ = _ => reflexivity
       | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped _ _ _ =>
           match goal with H : rw_cells psegs _ _ [CB 81 _] |- _ => exact (rw_cells_cb_mapped _ _ _ _ H ltac:(lia)) end
       | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.rt_real_memset _ => exact RTMk
       | |- mem_inv _ _ => eassumption
       | |- rng _ _ _ => first [exact RIMG| eapply rng_sub; [exact RFRS| lia| lia]]
       | |- ExecF.evtF _ _ _ _ => idtac
       | |- ?G => first [ lia | (idtac "UNSOLVED-F8" G; fail 1) ]
       end.
  clear RTMk.
  (* 40 sb ; li a0,-13 ; 15 sb (the shadow bytes 141 .. 195): A_tr_T1_tl *)
  eapply (A_tr_T1_tl RNG Q Fr); [exact SHB0| exact SB1| exact SHR| eassumption| exact RFRS|].
  intros mB SHRt MU3 WM3 MI3. clear SHR.
  cbn [map repeat app fksh_tl_cells fksh_tl_bytes] in SHRt.
  (* V's f8 shadow (set_shadow_f8's filled fact) across those stores *)
  lazymatch type of MU3 with munch _ ?mk0 ?mk1 =>
    lazymatch goal with POST : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemFill.filled mk0 _ _ _ |- _ =>
      assert (POSTk : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemFill.filled mk1 (shadow_of Fr + 60) (shadow_of Fr + 60 + 81)
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemFill.ms_bb 248))
        by (intros xx Hxx; rewrite MU3 by (cbn [outside]; repeat split; try exact I; lia); apply POST; exact Hxx) end end.
  carry MU3 WM3 SHAh. carry MU3 WM3 SHAl. carry MU3 WM3 SHT. carry MU3 WM3 FWS. carry MU3 WM3 FRC.
  lazymatch type of MU3 with munch _ ?mk0 ?mk1 =>
    assert (MUw : munch [(S1, S1 + 600); (Fr, Fr + 2048); (shadow_of Fr, shadow_of Fr + 256)] mk0 mk1)
      by (eapply munch_weaken; [| exact MU3]; unfold sub_fp; cbn [outside]; intros; lia) end.
  pose proof (munch_trans _ _ _ _ MU MUw) as MU2. pose proof (wmono_trans _ _ _ _ WM WM3) as WM2.
  clear MU WM MU3 WM3 MUw. rename MU2 into MU. rename WM2 into WM.
  (* li a1,81 ; mv a0,s10 *)
  zstep. zstep.
  (* jal __asan_set_shadow_00 *)
  zstep.
  lazymatch type of MU with munch ?W ?m0 ?m1 =>
    assert (RTMk : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.rt_real_memset m1) end.
  { pose proof RTM as RTMc. unfold id in RTMc. destruct RTMc as [RT1 RT2].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.rt_real_memset in *.
    change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in RT1, RT2 |- *.
    split.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.cell_munchA; [exact MU| | | | exact RT1].
      + cbn [disjoint_from Z.of_nat Pos.of_succ_nat Pos.succ]. repeat split; try exact I; lia.
      + cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. lia.
      + cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. lia.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_minvA.cell_munchA; [exact MU| | | | exact RT2].
      + cbn [disjoint_from Z.of_nat Pos.of_succ_nat Pos.succ]. repeat split; try exact I; lia.
      + cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. lia.
      + cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. lia. }
  assert (MPV : forall (mm : word -> option byte) bb, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemFill.filled mm (shadow_of Fr + 60)
                  (shadow_of Fr + 60 + 81) bb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped mm (shadow_of Fr + 60) 81).
  { intros mm bb FL xx Hxx. rewrite (FL xx) by lia. discriminate. }
  call (setshA_spec _ _ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.AsanSetShF6a.set_shadow_00_run6aF RNG
          _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ (shadow_of Fr + 60) 81).
  all: lazymatch goal with
       | |- _ = _ => reflexivity
       | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.mapped _ _ _ => eapply MPV; eassumption
       | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.rt_real_memset _ => exact RTMk
       | |- mem_inv _ _ => eassumption
       | |- rng _ _ _ => first [exact RIMG| eapply rng_sub; [exact RFRS| lia| lia]]
       | |- ExecF.evtF _ _ _ _ => idtac
       | |- ?G => first [ lia | (idtac "UNSOLVED-00" G; fail 1) ]
       end.
  lazymatch type of FWS with rw_cells _ ?mm _ ?cs => let ws' := zs_of cs in eapply (K mm ws') end.
  all: try reflexivity.
  all: try eassumption.
  all: cbn [map repeat app fksh_hd_cells fksh_hd_bytes fksh_tl_cells fksh_tl_bytes
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.fkloc_shcells
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.A_FKLOC_SHPAT]; eassumption.
Qed.
End TrT1.
