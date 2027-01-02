(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzRdOpsNrLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzAvailLoadWalkPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation evtF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.

 
Local Lemma sxb_smallL : forall r, 0 <= r < 128 -> sxb (Z_to_bv 8 r) = Z_to_bv 64 r.
Proof.
  intros r Hr. unfold sxb. f_equal. unfold bv_signed. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 8) with 256. change (Z.div 256 2) with 128.
  Z.div_mod_to_equations. lia.
Qed.

 
Local Lemma signed_smallL : forall a, 0 <= a < 2 ^ 63 -> bv_signed (Z_to_bv 64 a) = a.
Proof.
  intros a Ha. unfold bv_signed. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64).
  Z.div_mod_to_equations. lia.
Qed.

Local Lemma lts_ltL : forall a b, 0 <= a < 2 ^ 63 -> 0 <= b < 2 ^ 63 -> a < b ->
  bv_lts (Z_to_bv 64 a) (Z_to_bv 64 b) = true.
Proof. intros a b Ha Hb Hab. unfold bv_lts. rewrite !signed_smallL by lia. apply Z.ltb_lt. exact Hab. Qed.

 
Local Lemma swrap32_smallL : forall e, - 2 ^ 31 <= e < 2 ^ 31 -> bv_swrap 32 e = e.
Proof.
  intros e He. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.



Local Lemma shz_rdL : forall (m : mem) P len x,
  0 <= P -> 0 < len -> shz psegsAUS m P len -> P <= x < P + len ->
  exists k, ov_read_bytes psegsAUS m (wa (Z.shiftr x 3 + SHB)) 1 = Some [Z_to_bv 8 k] /\ addr_ok x k.
Proof.
  intros m P len x HP Hl (r & Hr & Hu) Hx.
  pose proof (nshz_pos P len HP Hl) as Hn.
  pose proof (shr3_mono P x HP ltac:(lia)) as M1.
  pose proof (shr3_mono x (P + len - 1) ltac:(lia) ltac:(lia)) as M2.
  set (i := Z.shiftr x 3 - Z.shiftr P 3).
  assert (EA : wa (Z.shiftr x 3 + SHB) = wa (shadow_of P + i)) by (unfold shadow_of; subst i; f_equal; lia).
  destruct (Nat.lt_ge_cases (Z.to_nat i) (Nat.pred (nshz P len))) as [Hlt | Hge].
  - exists 0. split; [| left; reflexivity].
    apply (u8ro_read psegsAUS m (shadow_of P) (shz_bytes P len r) i (Z_to_bv 8 0) _ Hu); [| subst i; lia | exact EA].
    unfold shz_bytes. rewrite nth_error_app1 by (rewrite repeat_length; exact Hlt). apply nth_error_repeat. exact Hlt.
  - exists r. split.
    + apply (u8ro_read psegsAUS m (shadow_of P) (shz_bytes P len r) i (Z_to_bv 8 r) _ Hu); [| subst i; lia | exact EA].
      unfold shz_bytes. rewrite nth_error_app2 by (rewrite repeat_length; exact Hge). rewrite repeat_length.
      replace (Z.to_nat i - Nat.pred (nshz P len))%nat with 0%nat by (unfold nshz in *; subst i; lia). reflexivity.
    + destruct Hr as [-> | (R1 & R2)]; [left; reflexivity | right; split; [exact R1 |]].
      assert (Hg : Z.shiftr x 3 = Z.shiftr (P + len - 1) 3) by (unfold nshz in *; subst i; lia).
      rewrite !Z.shiftr_div_pow2 in Hg by lia. change (2 ^ 3) with 8 in Hg. Z.div_mod_to_equations. lia.
Qed.

 
Local Lemma shad_rngL : forall (RNG : footprint) B N x,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG B N -> 0 <= B -> B <= x < B + N ->
  rng RNG (Z.shiftr x 3 + SHB) 1.
Proof.
  intros RNG B N x H HB Hx. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng in H.
  eapply rng_sub; [exact H | |];
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF,
      SHB;
    rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.
Qed.

 
Local Lemma shz_storeL : forall (m : mem) B N d (b : byte),
  shz psegsAUS m B N -> amem_rng B N -> 0 < N -> B <= d < B + N ->
  shz psegsAUS (write_to_mem m (wa d) [b]) B N.
Proof.
  intros m B N d b (r & Hr & Hu) RV HN Hd. exists r. split; [exact Hr |].
  assert (HB : 0 <= B) by (unfold amem_rng, HIGHMEM_LO in RV; lia).
  pose proof (nshz_pos B N HB HN) as Hn.
  assert (HL : Z.of_nat (length (shz_bytes B N r)) = Z.shiftr (B + N - 1) 3 - Z.shiftr B 3 + 1).
  { unfold shz_bytes. rewrite length_app, repeat_length. cbn [length]. unfold nshz in *. lia. }
  pose proof (shr3_mono B (B + N - 1) HB ltac:(lia)) as M.
  apply (u8ro_frame psegsAUS); [exact Hu | | | rewrite HL].
  1, 2: unfold amem_rng, SHB, HIGHMEM_LO in RV; cbn [length]; lia.
  unfold shadow_of. unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
  cbn [length]. Z.div_mod_to_equations. lia.
Qed.



Local Lemma blk_store1L : forall (m : mem) B (bs : list byte) d (b : byte) A fr lo hi,
  u8arr psegsAUS m B bs -> shz psegsAUS m B (Z.of_nat (length bs)) -> amem_rng B (Z.of_nat (length bs)) ->
  B <= d < B + Z.of_nat (length bs) ->
  rw_cells psegsAUS m A fr -> (A + Z.of_nat (cells_size fr) <= B \/ B + Z.of_nat (length bs) <= A) ->
  stk psegsAUS m lo hi -> (hi <= B \/ B + Z.of_nat (length bs) <= lo) -> lo <= hi ->
  mem_inv psegsAUS m ->
  u8arr psegsAUS (write_to_mem m (wa d) [b]) B (upd bs (Z.to_nat (d - B)) b)
  /\ shz psegsAUS (write_to_mem m (wa d) [b]) B (Z.of_nat (length bs))
  /\ rw_cells psegsAUS (write_to_mem m (wa d) [b]) A fr /\ stk psegsAUS (write_to_mem m (wa d) [b]) lo hi
  /\ mem_inv psegsAUS (write_to_mem m (wa d) [b])
  /\ munch [(d, d + 1)] m (write_to_mem m (wa d) [b]) /\ wmono psegsAUS m (write_to_mem m (wa d) [b]).
Proof.
  intros m B bs d b A fr lo hi ARR SZ RV Hd FR FA ST SA LH MI.
  pose proof (u8arr_bound psegsAUS m B bs ARR) as HB.
  assert (MU : munch [(d, d + 1)] m (write_to_mem m (wa d) [b])).
  { apply munch_write; [apply munch_refl | lia | cbn [length]; lia | cbn [inside length]; left; lia]. }
  assert (WM : wmono psegsAUS m (write_to_mem m (wa d) [b])) by (apply wmono_write; apply wmono_refl).
  split.
  { replace (wa d) with (wa (B + (d - B))) by (f_equal; lia). apply u8arr_write; [exact ARR | lia]. }
  split. { apply shz_storeL; [exact SZ | exact RV | lia | exact Hd]. }
  split.
  { apply (rw_cells_transport psegsAUS [(d, d + 1)] m _ A fr FR MU WM). cbn [disjoint_from]. split; [lia | exact I]. }
  split.
  { apply (stk_transport_disjoint psegsAUS [(d, d + 1)] m _ lo hi ST MU WM). cbn [disjoint_from]. split; [lia | exact I]. }
  split.
  { apply mem_inv_store; [exact MI |]. cbn [length].
    apply (u8arr_store_ok psegsAUS m B bs (d - B) (wa d) ARR); [lia | f_equal; lia]. }
  split; [exact MU | exact WM].
Qed.



Fixpoint fwd_copyB (l : list byte) (src dst n : nat) : list byte :=
  match n with
  | O => l
  | S k => fwd_copyB (upd l dst (nth src l (Z_to_bv 8 0))) (S src) (S dst) k
  end.

Lemma fwd_copyB_S : forall l src dst k,
  fwd_copyB l src dst (S k) = fwd_copyB (upd l dst (nth src l (Z_to_bv 8 0))) (S src) (S dst) k.
Proof. reflexivity. Qed.

Lemma fwd_copyB_length : forall n l src dst, length (fwd_copyB l src dst n) = length l.
Proof. induction n as [| n IH]; intros l src dst; cbn [fwd_copyB]; [reflexivity |]. rewrite IH. apply upd_length. Qed.

Local Lemma nth_upd_otherL : forall (l : list byte) i j x z, i <> j -> nth j (upd l i x) z = nth j l z.
Proof.
  induction l as [| y l IH]; intros [| i] [| j] x z H; cbn; try reflexivity; try lia. apply IH. lia.
Qed.

 
Lemma fwd_copyB_outside : forall n l src dst i z,
  ~ (dst <= i < dst + n)%nat -> nth i (fwd_copyB l src dst n) z = nth i l z.
Proof.
  induction n as [| n IH]; intros l src dst i z H; cbn [fwd_copyB]; [reflexivity |].
  rewrite IH by lia. apply nth_upd_otherL. lia.
Qed.

Local Lemma map_upd_atL : forall (l : list Z) i v,
  map (Z_to_bv 8) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadM.upd_at l i v) = upd (map (Z_to_bv 8) l) i (Z_to_bv 8 v).
Proof.
  induction l as [| h l IH]; intros [| i] v; cbn; try reflexivity. f_equal. apply IH.
Qed.

 
Lemma fwd_copyB_map : forall n (l : list Z) src dst,
  fwd_copyB (map (Z_to_bv 8) l) src dst n
  = map (Z_to_bv 8) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadM.fwd_copy l src dst n).
Proof.
  induction n as [| n IH]; intros l src dst; [reflexivity |].
  cbn [fwd_copyB OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadM.fwd_copy].
  rewrite (map_nth (Z_to_bv 8) l 0 src). rewrite <- map_upd_atL. apply IH.
Qed.



Definition gav_copy_msAU (pc : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state :=
  MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 (Z_to_bv 64 1) (Z_to_bv 64 2) s2 (Z_to_bv 64 SHB) s4 s5 s6 s7
          s8 s9 s10 s11 t3 t4 t5 t6)
     F (Z_to_bv 64 pc) fc None m (seg_rom psegsAUS).



Definition gav_copy_factsAU (m : mem) (RNG : footprint) (B : Z) (bs : list byte) (A : Z) (fr : list cell) (lo hi : Z)
    : Prop :=
  u8arr psegsAUS m B bs /\ shz psegsAUS m B (Z.of_nat (length bs)) /\ amem_rng B (Z.of_nat (length bs))
  /\ rng RNG B (Z.of_nat (length bs))
  /\ (forall x, B <= x < B + Z.of_nat (length bs) -> rng RNG (Z.shiftr x 3 + SHB) 1)
  /\ rw_cells psegsAUS m A fr /\ (A + Z.of_nat (cells_size fr) <= B \/ B + Z.of_nat (length bs) <= A)
  /\ stk psegsAUS m lo hi /\ (hi <= B \/ B + Z.of_nat (length bs) <= lo) /\ lo <= hi
  /\ mem_inv psegsAUS m.



Local Lemma gav_copy_iterAU :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (RNG : footprint) (B : Z) (bs : list byte) (A : Z) (fr : list cell)
         (lo hi src dst c : Z),
    gav_copy_factsAU m RNG B bs A fr lo hi -> 0 < B ->
    B <= src < B + Z.of_nat (length bs) -> B <= dst < B + Z.of_nat (length bs) -> 1 <= c < 2 ^ 31 ->
    evtF psegsAUS RNG
      (fun ms' => exists (t2' t3' : word) (b : byte),
         ms' = gav_copy_msAU (AddrAUS.f_gz_avail + 308) ra sp gp tp (Z_to_bv 64 (src + 1)) (Z_to_bv 64 (dst + 1))
                 t2' s0 s1 a0 (Z_to_bv 64 (dst + 1)) (Z_to_bv 64 (src + 1)) (Z_to_bv 64 (c - 1))
                 (Z_to_bv 64 (src + 1)) (Z_to_bv 64 (dst + 1))
                 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4 t5 t6 F fc (write_to_mem m (wa dst) [b])
         /\ nth_error bs (Z.to_nat (src - B)) = Some b)
      (gav_copy_msAU (AddrAUS.f_gz_avail + 232) ra sp gp tp t0 t1 t2 s0 s1 a0
         (Z_to_bv 64 dst) (Z_to_bv 64 src) (Z_to_bv 64 c) (Z_to_bv 64 src) (Z_to_bv 64 dst)
         s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).
Proof.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m RNG B bs A fr lo hi
         src dst c (ARR & SZ & RV & FPB & FPS & FR & FA & ST & SA & LH & MI) BP HS HD HC.
  assert (B0 : 0 <= B /\ B + Z.of_nat (length bs) <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia).
  destruct (shz_rdL m B (Z.of_nat (length bs)) src ltac:(lia) ltac:(lia) SZ HS) as (k1 & RD1 & OK1).
  destruct (shz_rdL m B (Z.of_nat (length bs)) dst ltac:(lia) ltac:(lia) SZ HD) as (k2 & RD2 & OK2).
  pose proof (FPS src HS) as FS1. pose proof (FPS dst HD) as FS2.
  destruct (nth_error bs (Z.to_nat (src - B))) as [b |] eqn:NB; [| apply nth_error_None in NB; lia].
  pose proof (u8arr_read psegsAUS m B bs (src - B) b (wa src) ARR NB ltac:(lia) ltac:(f_equal; lia)) as RDB.
  pose proof (u8arr_store_ok psegsAUS m B bs (dst - B) (wa dst) ARR ltac:(lia) ltac:(f_equal; lia)) as SOK.
  unfold wa in SOK.
  unfold gav_copy_msAU.
   
  zstep.
  zstep. brF_f U1. clear U1.
  zstep.
  zstep. brF_f U2. clear U2.
   
  zstep. zstep. zstep.
  destruct OK1 as [K0 | (K1 & K2)]; [subst k1; zstep; if_false |].
   
  2: rewrite (sxb_smallL k1) by lia.
  2: zstep.
  2: brF_t BR.
  2: zstep.
  2: replace (Z.land src 7) with (src mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  2: assert (R4 : 0 <= src mod 8 < 8) by (apply Z.mod_pos_bound; lia).
  2: zstep.
  2: lazymatch goal with
     | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
         replace c with true by (symmetry; apply lts_ltL; lia); cbv iota
     end.
   
  all: zstep.
  all: zstep.
  all: zstep.
  all: zstep.
  all: destruct OK2 as [K0' | (K3 & K4)].
  

  1, 3: rewrite K0'.
  1-2: zstep.
  1-2: if_false.
  3-4: rewrite (sxb_smallL k2) by lia.
  3-4: zstep.
  3-4: brF_t BR2.
  3-4: zstep.
  3-4: replace (Z.land dst 7) with (dst mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  3-4: assert (R5 : 0 <= dst mod 8 < 8) by (apply Z.mod_pos_bound; lia).
  3-4: zstep.
  3-4: lazymatch goal with
     | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
         replace c with true by (symmetry; apply lts_ltL; lia); cbv iota
     end.
   
  all: zstep.
  all: replace (le1 (Z_to_bv 64 (bv_unsigned b))) with [b] by (symmetry; apply le1_zxb).
   
  all: zstep.
  all: zstep.
  all: rewrite (swrap32_smallL (c + -1)) by lia.
  all: zstep.
  all: zstep.
  all: zstep.
  all: apply evtF_done.
  all: do 3 eexists.
  all: split; [| reflexivity].
  all: replace (c - 1) with (c + -1) by lia.
  all: reflexivity.
Qed.

 
Definition gav_copy_postAU (ra sp gp tp s0 s1 a0 s2 s4 s5 s6 s7 s8 s9 s10 s11 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (RNG : footprint) (B : Z) (bs : list byte) (A : Z) (fr : list cell)
    (lo hi : Z) (src dst : Z) (n : nat) : machine_state -> Prop :=
  fun ms' => exists (a1' a2' a3' a4' a5' t0' t1' t2' t3' : word) (m' : mem),
    ms' = gav_copy_msAU (AddrAUS.f_gz_avail + 344) ra sp gp tp t0' t1' t2' s0 s1 a0 a1' a2' a3' a4' a5'
            s2 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4 t5 t6 F fc m'
    /\ gav_copy_factsAU m' RNG B (fwd_copyB bs (Z.to_nat (src - B)) (Z.to_nat (dst - B)) n) A fr lo hi
    /\ munch [(dst, dst + Z.of_nat n)] m m' /\ wmono psegsAUS m m'.

 
Lemma gz_avail_copy_loop_walkAU :
  forall (n : nat)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (RNG : footprint) (B : Z) (bs : list byte) (A : Z) (fr : list cell)
         (lo hi src dst : Z),
    gav_copy_factsAU m RNG B bs A fr lo hi -> 0 < B ->
    B <= src -> src + Z.of_nat (S n) <= B + Z.of_nat (length bs) ->
    B <= dst -> dst + Z.of_nat (S n) <= B + Z.of_nat (length bs) -> Z.of_nat (S n) < 2 ^ 31 ->
    evtF psegsAUS RNG
      (gav_copy_postAU ra sp gp tp s0 s1 a0 s2 s4 s5 s6 s7 s8 s9 s10 s11 t4 t5 t6 F fc m RNG B bs A fr lo hi
         src dst (S n))
      (gav_copy_msAU (AddrAUS.f_gz_avail + 232) ra sp gp tp t0 t1 t2 s0 s1 a0
         (Z_to_bv 64 dst) (Z_to_bv 64 src) (Z_to_bv 64 (Z.of_nat (S n))) (Z_to_bv 64 src) (Z_to_bv 64 dst)
         s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m).
Proof.
  induction n as [| n IH];
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m RNG B bs A fr lo hi
           src dst FACTS BP HS1 HS2 HD1 HD2 HN.
  -  
    eapply evtF_cut.
    { apply (gav_copy_iterAU ra sp gp tp t0 t1 t2 s0 s1 a0 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m RNG B bs
               A fr lo hi src dst (Z.of_nat 1) FACTS BP); lia. }
    intros ms' (t2' & t3' & b & -> & NB).
    destruct FACTS as (ARR & SZ & RV & FPB & FPS & FR & FA & ST & SA & LH & MI).
    destruct (blk_store1L m B bs dst b A fr lo hi ARR SZ RV ltac:(lia) FR FA ST SA LH MI)
      as (ARR' & SZ' & FR' & ST' & MI' & MU' & WM').
    unfold gav_copy_msAU. change (Z.of_nat 1 - 1) with 0.
    zstep. if_false. zstep.
    apply evtF_done. unfold gav_copy_postAU, gav_copy_msAU. do 10 eexists.
    split; [reflexivity |].
    rewrite fwd_copyB_S. cbn [fwd_copyB]. rewrite (nth_error_nth bs _ (Z_to_bv 8 0) NB).
    change (Z.of_nat 1) with 1.
    split; [| split; [exact MU' | exact WM']].
    unfold gav_copy_factsAU. rewrite upd_length.
    split; [exact ARR' |]. split; [exact SZ' |]. split; [exact RV |]. split; [exact FPB |]. split; [exact FPS |].
    split; [exact FR' |]. split; [exact FA |]. split; [exact ST' |]. split; [exact SA |]. split; [exact LH | exact MI'].
  -  
    eapply evtF_cut.
    { apply (gav_copy_iterAU ra sp gp tp t0 t1 t2 s0 s1 a0 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m RNG B bs
               A fr lo hi src dst (Z.of_nat (S (S n))) FACTS BP); lia. }
    intros ms' (t2' & t3' & b & -> & NB).
    pose proof FACTS as (ARR & SZ & RV & FPB & FPS & FR & FA & ST & SA & LH & MI).
    destruct (blk_store1L m B bs dst b A fr lo hi ARR SZ RV ltac:(lia) FR FA ST SA LH MI)
      as (ARR' & SZ' & FR' & ST' & MI' & MU' & WM').
    pose proof (upd_length bs (Z.to_nat (dst - B)) b) as UL.
    assert (FACTS' : gav_copy_factsAU (write_to_mem m (wa dst) [b]) RNG B (upd bs (Z.to_nat (dst - B)) b) A fr lo hi).
    { unfold gav_copy_factsAU. rewrite UL.
      split; [exact ARR' |]. split; [exact SZ' |]. split; [exact RV |]. split; [exact FPB |]. split; [exact FPS |].
      split; [exact FR' |]. split; [exact FA |]. split; [exact ST' |]. split; [exact SA |].
      split; [exact LH | exact MI']. }
    unfold gav_copy_msAU.
    replace (Z.of_nat (S (S n)) - 1) with (Z.of_nat (S n)) by lia.
    zstep. brF_t BR.
    eapply evtF_mono.
    { eapply IH; [exact FACTS' | exact BP | rewrite ?UL; lia ..]. }
    intros ms' (a1' & a2' & a3' & a4' & a5' & t0' & t1' & t2'' & t3'' & m' & E & F2 & MU2 & WM2).
    unfold gav_copy_postAU. exists a1', a2', a3', a4', a5', t0', t1', t2'', t3'', m'.
    split; [exact E |].
    split.
    { rewrite (fwd_copyB_S bs _ _ (S n)). rewrite (nth_error_nth bs _ (Z_to_bv 8 0) NB).
      replace (S (Z.to_nat (src - B))) with (Z.to_nat (src + 1 - B)) by lia.
      replace (S (Z.to_nat (dst - B))) with (Z.to_nat (dst + 1 - B)) by lia.
      exact F2. }
    split.
    { eapply munch_trans; [eapply munch_weaken; [| exact MU'] | eapply munch_weaken; [| exact MU2]];
        intros x; cbn [outside]; lia. }
    eapply wmono_trans; [exact WM' | exact WM2].
Qed.

 
Lemma gav_copy_facts_introAU :
  forall (m : mem) (RNG : footprint) (B : Z) (n : nat) (bs : list byte) (A : Z) (fr : list cell) (lo hi : Z),
    rw_cells psegsAUS m B [CB n bs] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmt2SAU.buf_asanA m RNG B (Z.of_nat (length bs)) ->
    0 < Z.of_nat (length bs) ->
    rw_cells psegsAUS m A fr -> (A + Z.of_nat (cells_size fr) <= B \/ B + Z.of_nat (length bs) <= A) ->
    stk psegsAUS m lo hi -> (hi <= B \/ B + Z.of_nat (length bs) <= lo) -> lo <= hi ->
    mem_inv psegsAUS m ->
    gav_copy_factsAU m RNG B bs A fr lo hi.
Proof.
  intros m RNG B n bs A fr lo hi HCB BA LP FR FA ST SA LH MI.
  destruct BA as [Z0 | (SZ & AW & WSR & RB)]; [lia |].
  pose proof (u8arr_of_rw_cells psegsAUS m B n bs HCB) as ARR.
  pose proof (u8arr_bound psegsAUS m B bs ARR) as BB.
  assert (RV : amem_rng B (Z.of_nat (length bs))).
  { destruct AW as (RV8 & _). unfold amem_rng in *. unfold SHB, HIGHMEM_LO in *. lia. }
  unfold gav_copy_factsAU.
  split; [exact ARR |]. split; [exact SZ |]. split; [exact RV |]. split; [exact RB |].
  split; [intros x Hx; apply (shad_rngL RNG B (Z.of_nat (length bs)) x WSR ltac:(lia) Hx) |].
  split; [exact FR |]. split; [exact FA |]. split; [exact ST |]. split; [exact SA |]. split; [exact LH | exact MI].
Qed.

 
Lemma gav_copy_facts_cellAU :
  forall (m : mem) (RNG : footprint) (B : Z) (bs : list byte) (A : Z) (fr : list cell) (lo hi : Z),
    gav_copy_factsAU m RNG B bs A fr lo hi -> rw_cells psegsAUS m B [CB (length bs) bs].
Proof. intros m RNG B bs A fr lo hi (ARR & _). apply rw_cells_of_u8arr. exact ARR. Qed.


Local Lemma word_of_unsignedL : forall (a : word) p, bv_unsigned a = p -> a = Z_to_bv 64 p.
Proof. intros a p H. rewrite <- H. symmetry. apply Z_to_bv_bv_unsigned. Qed.

Local Lemma word_rangeL : forall (a : word) p, bv_unsigned a = p -> 0 <= p < 2 ^ 64.
Proof. intros a p H. rewrite <- H. pose proof (bv_unsigned_in_range _ a) as R. unfold bv_modulus in R. exact R. Qed.

Local Lemma shr3_offL : forall x k r, x mod 8 = 0 -> 0 <= x -> 0 <= k -> 0 <= r < 8 ->
  Z.shiftr (x + (8 * k + r)) 3 = Z.shiftr x 3 + k.
Proof.
  intros x k r Hm Hx Hk Hr. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

Local Lemma zeros_nthL : forall (n : nat) i, (i < n)%nat -> nth_error (repeat (Z_to_bv 8 0) n) i = Some (Z_to_bv 8 0).
Proof. intros n i H. apply nth_error_repeat. exact H. Qed.

 
Local Lemma land7_al8L : forall a, 0 <= a -> a mod 8 = 0 -> Z.land a 7 = 0.
Proof.
  intros a H0 H. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8. exact H.
Qed.

 
Local Ltac vsh x c SV ESV :=
  let k := eval vm_compute in (c / 8) in
  let r := eval vm_compute in (c mod 8) in
  replace (Z.shiftr (x + c) 3) with (Z.shiftr x 3 + k) by (rewrite <- (shr3_offL x k r) by lia; reflexivity);
  replace (Z.shiftr x 3 + k + SHB) with (SV + k) by (unfold id in ESV; lia).

 
Local Ltac shz_rd H k :=
  lazymatch type of H with u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (wa (B + k)) H
                  (zeros_nthL n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

 
Local Ltac gl_start PRE :=
  destruct PRE as (Ha & ERR & AIN & CE & CF & CA & CN & CI & (AL & SZ & RV) & MI & ST & GEO & FP & APART
                   & (GOT & SHV) & (FPB & FPS));
  match type of Ha with bv_unsigned ?a0 = ?p =>
    pose proof (word_rangeL a0 p Ha) as PR; pose proof (word_of_unsignedL a0 p Ha) as A0; subst a0 end;
  match type of ST with stk _ _ _ (bv_unsigned ?sp) =>
    pose proof (word_rangeL sp _ eq_refl) as SPR; pose proof (word_of_unsignedL sp _ eq_refl) as SPE;
    remember (bv_unsigned sp) as spz eqn:Espz; subst sp end;
  destruct GEO as (LO & SP16 & SPH & SPL & IL); destruct FP as (RIMG & RSTK);
  unfold A_SHGOT, A_SHVAR in GOT, SHV;
  match type of AL with ?p mod 8 = 0 =>
    match type of ST with stk _ ?m _ ?z =>
    pose proof (munch_refl [(z - 80, z)] m) as MU; pose proof (wmono_refl psegsAUS m) as WM;
    pose proof (nshz_248 p ltac:(lia) AL) as N31;
    unfold shz0 in SZ; rewrite N31 in SZ; unfold shadow_of in SZ;
    rewrite N31 in FPS; unfold shadow_of in FPS; change (Z.of_nat 31) with 31 in FPS;
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity);
    assert (P24 : 0 <= p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia);
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= z - 80)
      by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          Z.div_mod_to_equations; lia);
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB)
      by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia);
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB)
      by (unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          Z.div_mod_to_equations; lia);
    set (SV := Z.shiftr p 3 + SHB) in *; assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity; clearbody SV
    end
  end;
  unfold HIGHMEM_LO in SPL.



Local Ltac gl_frame1 ST FR :=
  zstep; carve_frame 80%nat ST;
  apply (rw_cells_split_CB psegsAUS _ _ [] 80 _ [] [16; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity];
  cbn [mk_CB_cells app] in FR.
Local Ltac gl_frame2 p AL :=
  zstep; rewrite (land7_al8L p ltac:(lia) AL); zstep; (let B := fresh "B" in brF_f B; clear B).
Local Ltac gl_frame3 p SV ESV SZ :=
  zstep; zstep; zstep; zstep; zstep; zstep; vsh p 120 SV ESV; shz_rd SZ 15.
Local Ltac gl_frame4 :=
  zstep; zstep; if_false;
  zstep.



Local Ltac gl_eof p SV ESV SZ :=
  zstep; zstep; zstep; vsh p 88 SV ESV; shz_rd SZ 11;
  zstep; zstep; if_false;
  zstep; rewrite (sx32_small 0) by lia; zstep; (let B := fresh "B" in brF_t B; clear B);
  zstep; zstep; zstep; vsh p 144 SV ESV; shz_rd SZ 18;
  zstep; zstep; if_false;
  zstep.




Definition gav_copy_head_postAU (p nin inp ain : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z) : machine_state -> Prop :=
  fun ms' => exists (j : list byte) (m' : mem),
    ms' = gav_copy_msAU (AddrAUS.f_gz_avail + 232) ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2
            (Z_to_bv 64 (p + 144)) (Z_to_bv 64 (p + 48)) (Z_to_bv 64 p)
            (Z_to_bv 64 inp) (Z_to_bv 64 nin) (Z_to_bv 64 ain) (Z_to_bv 64 nin) (Z_to_bv 64 inp)
            (Z_to_bv 64 (p + 136)) (Z_to_bv 64 (Z.shiftr p 3 + 17)) (Z_to_bv 64 (shadow_of p + 18))
            s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m'
    /\ rw_cells psegsAUS m' (bv_unsigned sp + -80) (CB 16 j :: gav_savedAU s6 s5 s4 s3 s2 s1 s0 ra)
    /\ munch [(bv_unsigned sp - 80, bv_unsigned sp)] m m'
    /\ mem_inv psegsAUS m' /\ stk psegsAUS m' lo (bv_unsigned sp + -80) /\ wmono psegsAUS m m'.

 
Local Ltac gl_loop SV ESV Espz FR MU MI ST WM :=
  unfold id in ESV; subst SV;
  apply evtF_done; unfold gav_copy_head_postAU, gav_copy_msAU, shadow_of;
  do 2 eexists; rewrite <- Espz;
  split; [reflexivity|];
  split; [exact FR|]; split; [exact MU|]; split; [exact MI|]; split; [exact ST| exact WM].

 
Lemma gz_avail_copy_head_walkAU :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (p err ain nin inp : Z) (RNG : footprint) (lo : Z),
    gav_load_preAU a0 sp p err ain nin inp m RNG lo -> ain <> 0 -> nin <> inp ->
    0 <= inp < 2 ^ 64 -> 0 <= nin < 2 ^ 64 ->
    evtF psegsAUS RNG
      (gav_copy_head_postAU p nin inp ain ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m lo)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gz_avail) fc None m (seg_rom psegsAUS)).
Proof.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m p err ain nin inp RNG lo PRE AN NI INR NIR.
  gl_start PRE.
  gl_frame1 ST FR.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  gl_frame2 p AL.
  gl_frame3 p SV ESV SZ.
  gl_frame4.
  destruct ERR as [E | E]; subst err.
  - rewrite (sx32_small 0) by lia. zstep. brF_t B1. clear B1.
    gl_eof p SV ESV SZ.
     
    rewrite (sx32_small ain) by lia. zstep. zstep. zstep. zstep. brF_f B4. clear B4.
     
    zstep. zstep. vsh p 48 SV ESV. shz_rd SZ 6.
    zstep. zstep. if_false.
    zstep. vsh p 136 SV ESV. shz_rd SZ 17.
    zstep. zstep. if_false.
    zstep. zstep. zstep. brF_f B5. clear B5.
     
    zstep. zstep. zstep. zstep.
    replace (Z.shiftr (p + 136) 3) with (Z.shiftr p 3 + 17) by (rewrite <- (shr3_offL p 17 0) by lia; reflexivity).
    gl_loop SV ESV Espz FR MU MI ST WM.
  - rewrite (sx32_small (-5)) by lia. zstep. brF_f B1. clear B1. zstep. zstep. brF_f B2. clear B2.
    gl_eof p SV ESV SZ.
    rewrite (sx32_small ain) by lia. zstep. zstep. zstep. zstep. brF_f B4. clear B4.
    zstep. zstep. vsh p 48 SV ESV. shz_rd SZ 6.
    zstep. zstep. if_false.
    zstep. vsh p 136 SV ESV. shz_rd SZ 17.
    zstep. zstep. if_false.
    zstep. zstep. zstep. brF_f B5. clear B5.
    zstep. zstep. zstep. zstep.
    replace (Z.shiftr (p + 136) 3) with (Z.shiftr p 3 + 17) by (rewrite <- (shr3_offL p 17 0) by lia; reflexivity).
    gl_loop SV ESV Espz FR MU MI ST WM.
Qed.
