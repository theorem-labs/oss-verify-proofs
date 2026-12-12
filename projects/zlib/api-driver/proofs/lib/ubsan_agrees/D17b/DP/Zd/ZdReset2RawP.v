(*         (Part D, ZD_P_SMALLS,           ): raw walks of deflateReset on the set-16 PLAIN image, the twin of
   DU/Zd/ZdReset2RawU (            's;                               ). The same 32-byte frame (ra, s0, s1) and call
   of deflateResetKeep (left to the caller); on Z_OK lm_init inline, with no UBSan re-checks or pointer guards and no
   level check: window_size, CLEAR_HASH (head[hash_size - 1] = 0 and a memset of the rest, return + 0x6c), the
   configuration_table row of the level (no branch), and the match state. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.   (* the P build's address table: qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.   (* addr! : compound table addresses *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require F_memset.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require DeflateLz.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zd Require Import ZdRawP ZdSmallRawP ZdResetRawP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdReset2RawP () := KReplay.lz_vm "##WlI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf$5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!uU>Z01!sD@!uNH1C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees3Lib4Step8ro_cellsC:!slU4D17b2DP5DPImg5psegsK!w+;4list02I!t|Z5Cells4cell00K!skf5!tx<3nat!wB/!sE71C;!vN]2Zd<ZdReset2RawP=cfg_tab_byte!v`C1C4!z'&9micromega;ZifyClasses;rew_iff_rev!zq82eq!zp>3add!sC<6of_nat!sF=to!sF@3mul!sC>ax!uRB5mkrelC!uL78!ui%fl!siB6mkapp!xL3!v8,!v}C3inj!sI68ZifyInst7Inj_Z_Z!u@EappI!yz@0!t6?@!wQ%_!w8%_eq!vv<8max_spec!x|9or!#4n?tI!tS5:ZM!uJ,!sW$!{g$00K!sRM3!sR6=Ring!sU+5Psatz06!sOK2!tLN!sRO1!tOK4!sO67EnvRing3Pol!#8<A!v0L5!sOK7I!#3Q@!wv76VarMap1t!t^8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!u[C7!sQ'!|67!su%5eKind!u|=uni!t\?4kind!xn8!t|36!sJF5!sJF3!sJF4K!v8L1!zP>5PExpr!x68!st13Op2!spG5!sIE1K!wQA1!t[I3!sm<!#CQ&2!tZE3!yL<8B!v^&!sH6!#3',CZ!sT$Checker_sou!z%?bool!#Fj-!sF81!t@A=!t@0!sR6!|q&4find!#;l76eq_ind!#Avf3C!#IQ?7Z_to_bv!#A^n8cfg_good!s{tlazy!s{tnice!s{o9cfg_chain!s|o>!#Ix&_sliceK!#NoC1!xgAD!xg&_obligation_1!#BM73and01!#?|74True!|=4!sB/!#Le[!{&%8!ui%wf!sma;!sm%bytes!}#,5Lists7ListDef6firstn!t7a:!wi&ize!t6;5skipn!#GC8!~U%_r!#K|o!ul$_eq_of_Z!td;3map!yGA;bv_unsigne!#6>25Peano2le00!uN23Nat!#Kq64Znat5Nat2Z6inj_le!sH+5!sG$8!sy$Na!shG7inj_add".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

(** the walker's forms of 2 * (hash_size - 1) (slli 32 ; srli 31) and of 2 * w_size (lwu ; slli 1) *)
Lemma lsl32_srl31 : forall h, 1 <= h < 2^31 -> Z.land ((h + -1) ≪ 32) 18446744073709551615 ≫ 31 = 2 * (h - 1).
Proof.
  intros h Hh. rewrite Z.shiftl_mul_pow2 by lia. change 18446744073709551615 with (Z.ones 64).
  rewrite Z.land_ones by lia. rewrite Z.mod_small by lia. rewrite Z.shiftr_div_pow2 by lia.
  change (2 ^ 32) with (2 * 2 ^ 31). rewrite Z.mul_assoc. rewrite Z.div_mul by lia. lia.
Qed.

Lemma zx32_dbl : forall w, 0 <= w < 2^32 -> bv_unsigned (zx32 (Z_to_bv 64 w)) ≪ 1 = 2 * w.
Proof.
  intros w Hw. unfold zx32. rewrite (unsigned_lit w) by lia. rewrite (Z.mod_small w) by lia.
  rewrite (unsigned_lit w) by lia. rewrite Z.shiftl_mul_pow2 by lia. lia.
Qed.

(* ===================================================================== *)
(** ** the entry: the frame, then the call of deflateResetKeep *)
(* zlib 1.4 (                 ; STATEMENT CHANGES on 1.4 code facts, plain ELF crc32_combine_gen+0xb0 .. crc32_combine+0x78,
                              ; the model row is Api14.deflateReset14 / lm_init14): the frame holds s2 (no free slot);
   s2 = &s->matches (`lui ; addw 1832 ; add s2,s0,a2`) and rc waits in s1 across the memset; after it ONE 8-byte store
   `sd zero,0(s2)` clears matches and insert together and `sw zero,32(s2)` clears slid (the 4 bytes at s + 5960, no
   field of the layout yet: taken and returned as a byte block, as in DU/Zd/ZdReset2RawU). *)

Lemma dr_entry : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (lo pv : Z),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + 32 <= bv_unsigned sp ->
  (forall (m0 : mem),
     mem_inv psegs m0 -> stk psegs m0 lo (bv_unsigned sp + -32) ->
     rw_cells psegs m0 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra] ->
     munch [(bv_unsigned sp + -32, bv_unsigned sp)] m m0 -> wmono psegs m m0 ->
     evt psegs Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_deflateReset + 0x1c))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2
                (Z_to_bv 64 pv) s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrP.f_deflateResetKeep) fc None m0 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrP.f_deflateReset) fc None m (seg_rom psegs)).
Proof.
  intros until pv. intros MI ST LOSP K.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  carve_frame 32%nat ST.
  (* addi sp ; sd ra ; sd s0 ; sd s1 ; sd s2 ; mv s0,a0 ; jal deflateResetKeep *)
  do 7 zstep.
  eapply K; eassumption.
Qed.

(** back from deflateResetKeep with rc <> 0: the epilogue returns it *)
Lemma dr_ret_bad : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' s0' s1' : word)
    (lo rc : Z),
  stk psegs m lo (bv_unsigned sp + -32) -> lo + 32 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra] -> -2^31 <= rc < 2^31 -> rc <> 0 ->
  evt psegs (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 rc) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (ret_pc ra) fc None m (seg_rom psegs) /\ stk psegs m lo (bv_unsigned sp))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 s0' s1' (Z_to_bv 64 rc) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateReset + 0x1c))) fc None m (seg_rom psegs)).
Proof.
  intros until rc. intros ST LOSP FR RCR RC0. pose proof (proj1 ST) as LO0.
  zstep. rewrite (bv_eqb_neq _ _ (lit_neq rc 0 ltac:(lia) ltac:(lia) RC0)). cbv beta iota.
  (* ld ra ; ld s0 ; ld s1 ; ld s2 ; addi sp ; ret *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  apply evt_done. split; [reflexivity|].
  release_frame FR ST (bv_unsigned sp). exact ST.
Qed.

(* ===================================================================== *)
(** ** lm_init, inline after rc = Z_OK: up to the memset of head *)

(** + 0x18 with rc = 0: window_size = 2 * w_size, head[hash_size - 1] = 0, and on to memset(head, 0, 2 * (hash_size - 1)) *)
Lemma dr_lm1 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ra' : word)
    (usp pv s ws hs ph : Z) (jws jlast : word),
  mem_inv psegs m ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  0 <= ws < 2^31 -> 1 <= hs < 2^31 -> 0 < ph -> ph mod 2 = 0 -> ph + 2 * hs <= 2^64 ->
  (s + 5968 <= ph \/ ph + 2 * hs <= s) ->
  ro_cells psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__w_size) [C4 (Z_to_bv 64 ws)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__hash_size) [C4 (Z_to_bv 64 hs)] ->
  ro_cells psegs m (s + AddrP.o_deflate_state__head) [C8 (Z_to_bv 64 ph)] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__window_size) [C8 jws] ->
  rw_cells psegs m (ph + 2 * (hs - 1)) [C2 jlast] ->
  (forall (m1 : mem) (a3' a4' a5' : word),
     mem_inv psegs m1 -> munch [(s + 104, s + 112); (ph + 2 * (hs - 1), ph + 2 * hs)] m m1 -> wmono psegs m m1 ->
     rw_cells psegs m1 (s + AddrP.o_deflate_state__window_size) [C8 (Z_to_bv 64 (2 * ws))] ->
     rw_cells psegs m1 (ph + 2 * (hs - 1)) [C2 (Z_to_bv 64 0)] ->
     evt psegs Q
       (* zlib 1.4: s2 = &s->matches for the stores after the memset; rc waits in s1 *)
       (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_deflateReset + 0x80))) (Z_to_bv 64 usp) gp tp t0 t1 t2 (Z_to_bv 64 s)
                (Z_to_bv 64 0) (Z_to_bv 64 ph) (Z_to_bv 64 0) (Z_to_bv 64 (2 * (hs - 1))) a3' a4' a5' a6 a7
                (Z_to_bv 64 (s + 5928)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrP.f_memset) fc None m1 (seg_rom psegs))) ->
  evt psegs Q
    (MS (mkR ra' (Z_to_bv 64 usp) gp tp t0 t1 t2 (Z_to_bv 64 pv) s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateReset + 0x1c))) fc None m (seg_rom psegs)).
Proof.
  intros until jlast. intros MI PVR PVH PV8 SR SH S8 WSR HSR PH0 PH2 PHH PHS SC CWS CHS CHD HWS HLAST K.
  pose proof (munch_refl [(s + 104, s + 112); (ph + 2 * (hs - 1), ph + 2 * hs)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* beqz a0 (taken: rc = 0) *)
  zstep. br_t B0. try clear B0.
  (* 1.4: ld s0 = state ; lui ; lwu w_size ; ld head ; lw hash_size ; addw ; add s2 ; slli ; addi ; sd window_size ;
     slli ; srli ; add *)
  do 5 zstep. rewrite (sx32_small hs) by lia. do 8 zstep.
  rewrite (lsl32_srl31 hs) in * by lia. rewrite (zx32_dbl ws) in * by lia.
  (* sh zero,0(a3) ; mv s1,a0 ; mv a0,a1 ; li a1,0 ; jal memset *)
  (* the store address as one atom (the step engine splits a sum at its last +) *)
  remember (ph + 2 * (hs - 1)) as ha eqn:Eha in *.
  zstep. zstep. zstep. zstep. zstep.
  subst ha. eapply K; eassumption.
Qed.

(* ===================================================================== *)
(** ** lm_init after the memset: the configuration_table row of the level, the match state, the return *)

(** zmodel's row (good, lazy, nice, chain), by component *)
Definition cfg_good (l : Z) : Z := fst (fst (fst (DeflateLz.configuration_table l))).
Definition cfg_lazy (l : Z) : Z := snd (fst (fst (DeflateLz.configuration_table l))).
Definition cfg_nice (l : Z) : Z := snd (fst (DeflateLz.configuration_table l)).
Definition cfg_chain (l : Z) : Z := snd (DeflateLz.configuration_table l).

(** deflate.c's configuration_table as the image holds it (.data.rel.ro: read through the overlay, so the walk needs
    these cells; the callers get them from prelro_cells0, as        's ZdParamsRawP.cfg_tab_bytesP) *)
Definition cfg_tab_bytes : list byte :=
  match image_bytes psegs AddrP.d_configuration_table 160 return list byte with Some b => b | None => [] end.
(*     (        ;            's finding on the U twin): the `return` annotation spares the elaborator's return-type
   inference (2.0-2.6 s); the elaborated term is IDENTICAL to the r2a text's (constr_eq      ) *)

(** the post: back at ra with a0 = Z_OK, the frame released, the eleven stores *)
Definition dr_lm2_post (F : bvmap 5 word) (fc : bv 32) (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo s lv : Z) (m : mem) (ms' : machine_state) : Prop :=
  exists (a1' a2' a3' a4' a5' a6' a7' : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(s + 128, s + 132); (s + 152, s + 156); (s + 152, s + 164); (s + 168, s + 176); (s + 180, s + 196);
              (s + 204, s + 212); (s + 5928, s + 5936); (s + 5960, s + 5964)] m m'
    /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp)
    (* zlib 1.4: matches and insert cleared by one 8-byte store at s + 5928; slid := 0 at s + 5960 *)
    /\ rw_cells psegs m' (s + 5928) [C8 (Z_to_bv 64 0)]
    /\ rw_cells psegs m' (s + 5960) [C4 (Z_to_bv 64 0)]
    /\ rw_cells psegs m' (s + AddrP.o_deflate_state__lookahead) [C4 (Z_to_bv 64 0)]
    /\ rw_cells psegs m' (s + AddrP.o_deflate_state__prev_length) [C4 (Z_to_bv 64 2)]
    /\ rw_cells psegs m' (s + AddrP.o_deflate_state__max_chain_length) [C4 (Z_to_bv 64 (cfg_chain lv))]
    /\ rw_cells psegs m' (s + AddrP.o_deflate_state__max_lazy_match) [C4 (Z_to_bv 64 (cfg_lazy lv))]
    /\ rw_cells psegs m' (s + AddrP.o_deflate_state__good_match) [C4 (Z_to_bv 64 (cfg_good lv))]
    /\ rw_cells psegs m' (s + AddrP.o_deflate_state__nice_match) [C4 (Z_to_bv 64 (cfg_nice lv))]
    /\ rw_cells psegs m' (s + AddrP.o_deflate_state__ins_h) [C4 (Z_to_bv 64 0)]
    /\ rw_cells psegs m' (s + AddrP.o_deflate_state__block_start) [C8 (Z_to_bv 64 0)]
    /\ rw_cells psegs m' (s + AddrP.o_deflate_state__match_length) [C4 (Z_to_bv 64 2)]
    /\ rw_cells psegs m' (s + AddrP.o_deflate_state__match_available) [C8 (Z_to_bv 64 0)].

(*     (        ,           ; proof-only): the configuration_table row of a SYMBOLIC level as four halfword cells, so
   dr_lm2 walks once instead of once per level (was: 10 walks of 27 steps, 164 s, + a 30 s Qed) *)
Lemma ro_cells_slice : forall m A bs k cs,
  ro_cells psegs m A [CB (length bs) bs] ->
  cells_wf cs -> cells_bytes cs = firstn (cells_size cs) (skipn k bs) -> (k + cells_size cs <= length bs)%nat ->
  ro_cells psegs m (A + Z.of_nat k) cs.
Proof.
  intros m A bs k cs [Hwf Hb] Wcs Ebs Hk. split; [exact Wcs|].
  cbn [cells_bytes cbytes] in Hb. rewrite app_nil_r in Hb.
  rewrite <- (firstn_skipn k bs) in Hb.
  apply (proj1 (bytes_at_app _ _ _ _ _)) in Hb. destruct Hb as [_ Hb].
  rewrite length_firstn in Hb. replace (Nat.min k (length bs)) with k in Hb by lia.
  rewrite <- (firstn_skipn (cells_size cs) (skipn k bs)) in Hb.
  apply (proj1 (bytes_at_app _ _ _ _ _)) in Hb. destruct Hb as [Hb _].
  rewrite Ebs. exact Hb.
Qed.

(* byte lists compared by value (vm_compute leaves bv records whose proof parts differ syntactically) *)
Lemma bytes_eq_of_Z : forall l1 l2 : list byte, map bv_unsigned l1 = map bv_unsigned l2 -> l1 = l2.
Proof.
  induction l1 as [|a l1 IH]; intros [|b l2] H; cbn in H; try discriminate; [reflexivity|].
  injection H as Hab Hl. f_equal; [apply bv_eq; exact Hab| apply IH; exact Hl].
Qed.

Lemma cfg_row_cells : forall m lv, 0 <= lv <= 9 ->
  ro_cells psegs m AddrP.d_configuration_table [CB 160 cfg_tab_bytes] ->
  ro_cells psegs m (16 * lv + AddrP.d_configuration_table)
    [C2 (Z_to_bv 64 (cfg_good lv)); C2 (Z_to_bv 64 (cfg_lazy lv)); C2 (Z_to_bv 64 (cfg_nice lv)); C2 (Z_to_bv 64 (cfg_chain lv))].
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdReset2RawP ()) [] "#%1+p%1p%2p%3p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1g002;Q10Q11Q!sJ%:O1S1;O1pB1000g002]S1<g003;S1=g003VS1>g0042S1?f0O2Q1>f0g004PS1@g004nS1AQ!tE%BO1S1CO2O2S1Dg005SS1Eg006YS1Ff2Q1@!u--A!u=1A!s%1!s>/!uP&G!s,%HO1!s$=S1Ig007aS1Jg008AS1Kg009Fg00:KS1LQ!s%~!s%~!s%~!s%~!s%~!s%8g00:jS1M!xw%N!s,%O!y1,PO1!s$~!s$~!s$~!s$@S1Qg00;IO2g00<cS1RQ1KO1O3O4g00=CS1Sg00=nS1TQ1<g00>HS1UQ!}:$>eS1Vg00?ES1Wg00?eS1X!~`$6O1S1Yf2O2S1ZO1S1[O1S1\O2S1]Q1UQ1ZQ1IO2S1^O3S1_Q!t'$Q!s~'@BS1`Q1?Q1ZO2S1aO2S1bQ1^O3g00@_S1c!sT$<!s]%O1Q1<f0i201xpB0120!s>-!u&%AD!s9%f1f0O3O1i211y!sR$1!sX']Q1bg00AbS1d!t+'!s%/U!t3$!sT'!s19U!t?+BHS1e!s1&b!s<+CEQ1U!tR$2O4O2i221m!sb$2i231n!s1$3Q1I!s%$e!s]$IO2Q1\Q1ag00CiS1fg00DNS1g!ti-V!s%$!ta9g!so'Vf0O1O2!s>'[Q1aQ1f!sA$!sr+W!sa0V!s:$`Q!#8b$!s<%S1hg00DmS1i!x2$Z!t,'ZO2O<O<OBQ1^!s%$!s=%^O2O<g00EZS1j!x@'g00F<S1kQ1=g00FVS1l!sA'!xw'aQ1ZO3O2Q1=Q1>!t6$?!sD0?O3O2O2!tn%Q1XQ1Yf3O2S1mO2S1nQ1<p-0p-0!uQ'Jg00G2S1og00G^S1pg00HJS1q!w`%I3S1r!sO$NO2S1sQ!s4&MO2S1t!z6$I\S1uQ!sW$Q1tQ1s!s<$JHS1v!#;T$wQ1JQ1oQ1pQ!s}'K4!s-&]!s-%L>!#;0$2!se$Q1tO3S1xQ!s~'g00L\!s-%ME!t6$YO2!sL$!t^'OO2O3Q!t@%!t='uQ1x!s9$Q1RQ1o!}r$3!tk$MnS1y!s9$g00NN!t$%NlS1zQ1<f2O2f1g00OJ!|;$O4S1{g00OhS1|!s8$g00PFS1}g00PjS1~!s;'QUS20g00R4S21Q21g00RTS22g00S4S23Q!sQ&Q20Q!sG$Q!sB%XS24!sB:T<S25!sB7f4O6g00T`S26!sb:UDS27!uR%UoS28!vG$3O2S29g00VRS2:g00W9!sI%W\S2;!vz+!sT&2!w]&S2<O3S2=O4g00X?S2>O7O7S2?Q!u09Q!tc9Q!t^$Q2=g00X_S2@Q!tA&?O2S2AO4Q2>O7!scB9Q2:Q!sS+S2BO7O7g00YFS2CQ21O1Q1}!sg9!tzWAQ2@Q2<!tj+!wT95O6S2DO7Q!tQ'!s{?g00YhS2!{0$!uw&IO2S2FQ29O3!uU$!sB%=Q2FO3!tI&O8O8g00ZK!t#,2O2S2Gg00Zmf0f2Q1eg00[_S2Hg00\?S2I!~z%!s6%_f0f2O2Q2IO3dg00]K!wB%f1O3O4S2Ji244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x!#8x$7i284__x!#5f$8i294__p!sB%9i2:4__p!sB%:!#4/0kQ1=f!#4p%f0!#4`%!z1$KO!zk$L!#5B%2K!#5B,f0Q1?O3S2M!~P%!#5d$?!}r$4!#5g+UQ1I!uj$1UQ1m!w,&NO3!#Ii$!s++127!s+$8!s+$9!s+$:f0Q1>f5Q1CO2Q!#70%!tk$5O2S2OO2f5f1f!}?$i2;7__arith!v9$;i2<2z0!s2$<i2=2H!s2%=O4Q1_g00]j!tm+Q1VQ1WQ1mO1S2P!#5Z$<Q1EQ1Ff5f0Q1JQ1Kg00^FS2Qg00_KS2RQ19g00`1S2Sf4O1O2O1!sO%Q2QQ!sE'aFS2T!sE=b[S2U!sE=d0S2V!sE,!#A4'!s$%4i2>1z!x>$>g00eFf4!uB$JQ1;g00faS2WQ1:Q1?g00gDS2X!s4%O2O3S2Y!sO%Q!s/l!t:%@!#Mr,!#Mf-!#MZ$2Z!#Ce/2[Q!tc%2[!#92$!sp23O1!sG&!s4&!u1%\!tna4O1S2]!tH']!sz%^!sV4^!sh=5O1S2_!sh'_!sh%`!shO!#Q0-B!v0/a!s|'a!s|%b!sa6!vd%S2c!sR'c!sR%d!t57!w?&e!sR'e!sR%f!vbX!uH>A!t</gO1S2h!tA'h!xK/!s`2Y!xO'Y!tf%i!sN4!vv5!v2+!ug+!uDtGO1S2j!u7'j!u7>@Q17O1S2k!sS'k!u?%l!sV4l!u?~!u?3!s85i!s8F!uH+HO1S2m!uH'm!uH%n!sM4!xb$!x[%o!xg%p!sZ'p!sZ%q!uOa`!u'F!w/G!u1+!t^~!t^'!}3/8!v4%r!v4'r!v4%s!s[4s!u%~!u%3l!tLF!s/+\!t^s!tLGf!tL4!sA+^!t^~!t^&!tL5!t^>i!t^mRQ1;!#=u,!s$~!s$~!s$~!s$IS2tQ2P!vu$!#B&+Q2Sf3!#BD7Q2T!s@<U!s@<V!s@,!#Bs0S2uf1g00h7S2vg00hRS2wQ1=Q!s+22wO2S2xO2S2yO2g00hnS2zQ2v!sC$yQ!s2,x!s2-w!s2$zO4!s$%g00iJQ2uO!#[\%!#Sh$Q!#S]%Q!#SP$1O2Q!#S:%!#NRu9!#P>K!#Pv'CO2S2{!#Mg&!#Nl,!#TJ7Q2B!s@<!#QYE!tA%!#Dk'!t{'!swb2e!srm!#<6%!#Ao%|!tsn]!srnh!srnj!v[p2ZO1S2}!tnn_O2S2~!#XWN!{4,!s$48Q2GQ2J!#T}$!#Tq$!#Th$!#T`$!u;$DQ1k!#g&&Q1?O3!s60!z{&!s;02e!s62|!s62]!s62h!s62j!s62}!s62_O3!tP,C!#cV$!s$1!#Tg-f0f4f3O2!#T#$!so,3!uD23!uD73!uD23!uD23!uD23!uD23!uD23!uD23!uD/3!uD:!sU,4!u&24!u&74!u&24!u&24!u&24!u&24!u&24!u&24!u&/4!u&8!sC$yQ1;O1S30g00jQS3!#:H4Sf5!#;>;!s@;U!s@<V!s@,!#;>132O1g00k[S33!#V~$l:S34Q!s>&mCS35Q1;Q1WQ2OO1Q2t!s_%f!#ow%f5!w>$g00maS36!{~$?!|+'TQ30Q!uS81!uS<!s@;U!s@<V!s@,!uS37O1Q!uN$Q34Q!s4%!uD+K!uD-i2?2LV!{{$?i2@2lv!~E$@S38!#^^'!#_$%!s1%CO2S39O2g00n?S3:!u\8Q1?!u];!sA=U!sA=V!sA-!u`3!ye$<!uc-;!uc/1XQ1Y!#\1$!uk'S3=Q1e!zI$<!t:&!x%%!s/bR!sv$O3S3>O!#Ci0!{a+!#l`$oYS3?!tn$<g0105Q1:O1S3@Q3<O4Q!sA'Q3@Q3=O4O3dO3!w[$?f6f0f5O7!s4$=f0O1!}7,5!~T75!~T25!~T25!~T25!~T25!~T25!~T25!~T/5!~T:!sS'6!tp76!tp26!tp26!tp26!tp26!tp26!tp26!tp/6!tp6Q!}b>7!}b<!s@;U!s@<V!s@,!{$3A!}b0A!z}4f7!z|-!#4/,7!vo-!#4/%!#ba%!}s0!#Dz&!s6$!sG&!$3:$Q!}u<!sZ&!}z<!sF@U!sFBV!sF3!v/3BO1S3C!v2-B!~16!#GI'!~6,D!~652]!}a3!s86_!sJ6!}{@!}[1C!}l3D!}l18f0f7!}l97!{e27!{e27!{e27!{e27!{e27!{e27!{e/7!{e8!sQ'8!tY28!tY28!tY28!tY28!tY28!tY28!tY/8!tY4Q!}>>9!}><!s@;U!s@<V!s@,!z53E!}>0E!}>59!}>99!vX%!}9%2e!}402e!}/%2e!}&C2e!|}<!sA<U!sA=V!sA-!u_3FO1S3G!ub-F!|n52e!|i0H!|iHh!s831Y!sJ4_!|iOG!|i3H!|i1:f0f9!|i99!z~29!z~29!z~29!z~29!z~29!z~/9!z~6!sO':!tG2:!tG2:!tG2:!tG2:!tG2:!tG/:!tG2Q!|E>;!|E<!s@;U!s@<V!s@,!yd3I!|E0I!|E5;!|E9;!vF%!|E&|!|E1|!|E&|!|ED|!|E=|!|E=|!|E=|!u_;JO1S3K!ub-J!|E6|!|E0L!|EHj!s84k!s86!|E,S3M!|HDK!|H3L!|H1<f0f;!|H9;!zo2;!zo2;!zo2;!zo2;!zo/;!zo4!sM'<!t52<!t52<!t52<!t52<!t5/<!t50!{|?=!{|<!s@;U!s@<V!s@,!yC3N!{|0N!{|5=!{|9=!v4%!{|&]!{|1]!{|&]!{|D]!{|=]!{|=]!{|=]!u_;OO1S3P!ub-O!{|6]!{|0Q!#C-X!#9C41Y!#9CNP!{y3Q!{y1>f0f=!{y9=!zZ2=!zZ2=!zZ2=!zZ/=!zZ2!sK'>!s{2>!s{2>!s{2>!s{/>!s{-!{U?!#T7;!s@<U!s@<Vf!#T4;R!{U0R!{U5?!{U9?!uz%!{U&h!{U1h!{U&h!{UDh!{U=h!{U=h!{U=h!u_;SO1S3T!ub-S!{U6h!{U0U!{U6_!{17!#7|DT!{%3U!{%1@f0f?!{%9?!yt2?!yt2?!yt/?!yt0!sI'@!si2@!si2@!si/@!si+!z]?A!z]<!s@;U!s@<V!s@,!w|3V!z]0V!z]5A!z]9A!uh%!z]&j!z]1j!z]&j!z]Dj!z]=j!z]=j!z]=j!u_;WO1S3X!ub-W!z]6j!z]0Y!z]J!s822r!s86!#74MX!{13Y!{11Bf0fA!{19A!z62A!z6/A!z6-!sG'B!sW2B!sW/B!sW&!ze?C!ze<!s@;U!s@<V!s@,!x+3Z!ze0Z!ze5C!ze9C!uV%!ze&}!ze1}!ze&}!zeD}!ze=}!ze=}!ze=}!u_;[O1S3\!ub-[!ze6}!ze0]!zeG!#G_5!ze4!s/,!#^K&!#f8&!zzL\!zz3]!zz1Df0fC!zz9C!z9/C!z9+!sE'D!sE/D!sE$!zV?E!zV<!s@;U!s@<V!s@,!wu3^!zV0^!zV5E!zV9E!uD%!zV&_!zV1_!zV&_!zVD_!zV=_!zV=_!zV=_!u_;_O1S3`!ub-_!zV6_!zV0a!zV6!zDF2e!zD3!sF2]!zVV`!zV3a!zV1Ff0fE!zV1!wn&!z#$!#gk%C!wn&39!wq$C!wfC1!#5t;!sA=U!sA=V!sA-!wf3bO1S3c!wf-b!wf51!#5{-S3d!wfH!wT9!wkC1Y!wkVc!wk3d!wkBn2001000010211000!s'$!sF~!sF51!sF~!sFZi2A1CpB212AQ1Sg010_S3eg0119S3fQ2PQ1PO2S3gQ1Q!#3p$1UQ1n!}u$S3h!xA$!$QK,!$IF$!$QK%3iO2Q1c!$kS%3eQ1VQ1>g011PQ3gQ3hQ1d!sC$g!$kv,<g0122!$lo&VQ1Ug012R!tX$n!$lLDhQ1iQ1m!s%$!$ku$mO2O<Q1PQ2_!s9&2_O2OBQ1QQ3i!s9&3i!sL%!$l>$m!#9B%=!$\&&m!zG&<!tR$mO!$l4,m!$l4/n!$l484!s8%!$l-%!$l1-Q1oQ1w!{f$oO1O3!{S$oO1Q1{!$<mC!$4_9!$fW<DQ!$eH$Q!$eCY!$dn86O6!$5DA<Q2@Q!$=R7!s]@!$dw$9Q2~O3!$>G+!wq$!$e,+!$5~@!s+$8!s+$9!s+$:i2B4__p!#3,$B!wW4kQ2LQ1=f3Q!$b}'f5Q1>f2!#7f&!{i$f2!#<h$3i!$5$,!$bo=!s+$Bf0!#=L$f6!sn&!y3$6O2S3j!y]&!z-$3jO2f6f1f2!$$6$212;!$bo$!$bi'3eQ!}U%34Q2uO1O2!}W$eO9Q2Nf0O6!sP%i2C1H!ua$C!s+$?!s+$@!s+$2o").
Qed.

(* the row's halfwords, zero-extended by lhu, are the zmodel values (all below 2^16) *)
Lemma zx16_small : forall x, 0 <= x < 2^16 -> zx16 (Z_to_bv 64 x) = Z_to_bv 64 x.
Proof.
  intros x H. unfold zx16. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616.
  rewrite (Z.mod_small x 18446744073709551616) by lia. rewrite Z.mod_small by lia. reflexivity.
Qed.

Lemma cfg_rng : forall lv, 0 <= lv <= 9 ->
  0 <= cfg_good lv < 2^16 /\ 0 <= cfg_lazy lv < 2^16 /\ 0 <= cfg_nice lv < 2^16 /\ 0 <= cfg_chain lv < 2^16.
Proof.
  intros lv H.
  assert (C : lv = 0 \/ lv = 1 \/ lv = 2 \/ lv = 3 \/ lv = 4 \/ lv = 5 \/ lv = 6 \/ lv = 7 \/ lv = 8 \/ lv = 9) by lia.
  destruct C as [->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]];
    unfold cfg_good, cfg_lazy, cfg_nice, cfg_chain; vm_compute; repeat split; first [discriminate | reflexivity].
Qed.

Lemma dr_lm2 : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo s lv : Z) (jla jpl jmc jml jgd jnc jih jbs jmlen : word) (jmi jsl jmas : list byte),
  mem_inv psegs m -> stk psegs m lo (bv_unsigned sp + -32) -> lo + 32 <= bv_unsigned sp ->
  rw_cells psegs m (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra] ->
  0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  (s + 5968 <= AddrP.d_configuration_table \/ AddrP.d_configuration_table + 160 <= s) ->
  ro_cells psegs m (s + AddrP.o_deflate_state__level) [C4 (Z_to_bv 64 lv)] -> 0 <= lv <= 9 ->
  ro_cells psegs m AddrP.d_configuration_table [CB 160 cfg_tab_bytes] ->
  rw_cells psegs m (s + 5928) [CB 8 jmi] ->      (* matches and insert, as the one 8-byte store sees them *)
  rw_cells psegs m (s + 5960) [CB 4 jsl] ->      (* slid: no field of the layout yet *)
  rw_cells psegs m (s + AddrP.o_deflate_state__lookahead) [C4 jla] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__prev_length) [C4 jpl] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__max_chain_length) [C4 jmc] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__max_lazy_match) [C4 jml] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__good_match) [C4 jgd] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__nice_match) [C4 jnc] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__ins_h) [C4 jih] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__block_start) [C8 jbs] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__match_length) [C4 jmlen] ->
  rw_cells psegs m (s + AddrP.o_deflate_state__match_available) [CB 8 jmas] ->
  evt psegs (dr_lm2_post F fc ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo s lv m)
    (MS (mkR (Z_to_bv 64 (addr! (AddrP.f_deflateReset + 0x80))) (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2
             (Z_to_bv 64 s) (Z_to_bv 64 0) a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (s + 5928)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrP.f_deflateReset + 0x80))) fc None m (seg_rom psegs)).
Proof.
  intros until jmas. intros MI ST LOSP FR SR SH S8 SS CTD CLV LVR CTAB HMI HSL H2 H3 H4 H5 H6 H7 H8 H9 H10 H11.
  pose proof (proj1 ST) as LO0.
  pose proof (cfg_row_cells m lv LVR CTAB) as CROW. clear CTAB.
  pose proof (munch_refl [(s + 128, s + 132); (s + 152, s + 156); (s + 152, s + 164); (s + 168, s + 176); (s + 180, s + 196);
                          (s + 204, s + 212); (s + 5928, s + 5936); (s + 5960, s + 5964)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  (* mv a0,s1 ; lw level *)
  zstep. zstep. rewrite (sx32_small lv) by lia.
  (* 1.4: sd zero,0(s2) (matches + insert) ; sw zero,32(s2) (slid) ; auipc ; add ; slli ; add *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  (* the row's address as CROW states it (slli 4 = * 16), in the stepper's address form: the symbolic part, then the
     literal *)
  rewrite (Z.shiftl_mul_pow2 lv 4) by lia. change (2 ^ 4) with 16. rewrite (Z.mul_comm lv 16).
  rewrite (Z.add_comm _ (16 * lv)).
  (* four lhu (the row) ; li 2 ; the ten other stores ; the epilogue (ld ra ; ld s0 ; ld s1 ; ld s2 ; addi sp ; ret) *)
  zstep. zstep. zstep. zstep.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  destruct (cfg_rng lv LVR) as (RG & RL & RN & RC).
  rewrite ?(zx16_small (cfg_good lv) RG), ?(zx16_small (cfg_lazy lv) RL), ?(zx16_small (cfg_nice lv) RN),
          ?(zx16_small (cfg_chain lv) RC) in *.
  apply evt_done; unfold dr_lm2_post; do 8 eexists; split; [reflexivity|];
    split; [eassumption|]; split; [eassumption|]; split; [eassumption|];
    split; [release_frame FR ST (bv_unsigned sp); exact ST|];
    repeat (split; [eassumption|]); eassumption.
Qed.
