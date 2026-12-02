(*                      (                                         , under             's                  ;                      ):
   AU D17b/DUAU/Tr2/Zd/A_dbF = the 11-15 Both route of       D17b/Both/DUA/Zd/A_dbF.v (md5                                 ,
   unreplayed; five-pattern replay guard OK): port_r4 +            , then retarget_r5 +             (bundle                          ,
                     ). DIS COMPARE AU r2 vs the 17b ASan+UBSan Both build (            's                  ; re-run by           with
            's           ): deflateBound 1 / 1 instruction EQUAL; deflateBound_z 1220 bytes / 305 instructions on both, EQUAL up to
   addresses (2 differing normalised instructions = the low halves of two auipc + ld pairs: deflateBound_z+0x64, the .got slot of
   __asan_shadow_memory_dynamic_address, the same symbol on both; deflateBound_z+0x12c, an 8-byte .rodata constant, the same value).
   RETARGET: 2 FIXED rows (adbA_fp's image range -> AddrAU.img_lo / AddrAU.img_hi - AddrAU.img_lo), no REVIEW line; namecheck
   against AddrAU: 4 names, 0 missing; decscan: the value 2^31 only (INT_MIN arithmetic of UBSan's |wrap| check); hexdec: the
   source's forms. COMMENTS: five 11-15 image addresses in the Both comments are removed (symbol + offset only;                     ).
   SPEED SPLIT (     gate; proof-only): the paths-only port's adb_walkA Qed took 2.218 s u at load 82 (the UBSan checks add steps;
   the ASan twin's slowest sentence is 1.27 s). Its continuations SEL (deflateBound_z+0x330) and TAIL (+0x140) are lifted to the
   Section lemmas adb_selA / adb_tailA (premises = the walk's context at those points, same names; proof text moved verbatim;
                          ,                         ): slowest sentence now 1.44 s u. Statements and proofs are otherwise the Both
   text's. *)
(*            (shared C5               , rules                ):                         ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                            1 border Require(s) re-pointed at the twin's D17b/ texts, 31 line(s) changed; nothing else differs *)
(* reloc14 eec703f9b0803061c6c79c0ddb3d4f0e *)
(*                    (      's cut): the BOTH re-walk of DUA/Zd/A_dbF.v (template md5         ) on the both
   deflateBound_z (305 insns; both listing l.103471-      ). What the both code adds (FNDIFF r1):
   - alignment checks to unimp: the stream (+ 0x5c), the state (+ 0xc4), the reloaded state (+ 0x14c: null too) and
     the gzip header (+ 0x1f0), closed by USpTac.land7_mod8;
   - |wrap| by UBSan's check (`lw t0 ; bgez ; neg ; negw ; mv ; bne -> unimp ; sext.w`, + 0x16c .. + 0x184) where ASan
     has `sraw ; xor ; subw`: wrap = INT_MIN traps, so adb_walkA asks -2^31 < wrap (OLD/NEW row to             ,
                      ); the two paths meet at + 0x184 (JOIN below);
   - the name and comment loops check the pointer against -1 at their heads (`li t1,-1` before, `beq t2,t1 -> unimp`
     each byte) and use t2 / t3 / t4 for ASan's t1 / t2 / t3: adb_loopN / adb_loopC are RE-STATED, and t4 (x29) is
     no longer the caller's at the return (adb_walkA's continuation quantifies it, same row);
   - every pc from + 0x5c on moves (TAIL + 0x130 -> + 0x140, NAMEP + 0x224 -> + 0x254, COMMP + 0x278 -> + 0x2b0, HCP
     + 0x2cc -> + 0x30c, SEL + 0x2f0 -> + 0x330, CONS + 0x364 -> + 0x3a4); the image length changes (AU: AddrAU.img_hi - AddrAU.img_lo).
   adbA_geo, adbA_str, adbA_hdr and the arithmetic lemmas are the template's; adb_walkA is RE-STATED with whole paths.
   The step comments are the ASan template's unless marked "both". *)
(*         (contract 11,           item 2;           ): THE WALK of deflateBound(strm = pv, sourceLen = n) on the set-17
   dsl ASan image (f_deflateBound, 1080 bytes), in the footprint form (evtF over RNG), for a stream whose state
   passes deflateStateCheck: the 16-byte frame (ra stored), the two conservative bounds, deflateStateCheck inline
   (zalloc / zfree / state / state->strm loads, each behind its shadow byte; the status by two compares and the bit
   table in .rodata), the wrapper switch (raw 0; zlib 6 or 10; gzip 18, or the user header: extra, extra_len, the name
   and the comment counted by two inline byte loops whose every byte passes ASan's 1-byte check, the header CRC), then
   the selection (the tight bound at w_bits = hash_bits = 15, else the stored or the fixed bound). a0 =
   ZdRawU.dbound_res n (ZdRawU.dwrap ..) wb hb lvl, U's model values. adb_loopN / adb_loopC: the two loops by induction
   on the bytes to go. The header and its strings are read after the frame store, so adbA_hdr places them apart from
   the frame.
   zlib 1.4 (                 ;                  holds the code read): deflateBound is `j deflateBound_z` and the
   body is deflateBound_z; the shadow base is in a7 and n + 7 in a6; the sums saturate (sat_toA below: for
   n < 2^32 none wraps); the wrapper switch is on |wrap| with the default 18, so the user header is read for
   wrap = 2 and for wrap = - 2 (adb_walkA's header premise is on Z.abs wrap = 2). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_drkStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dkitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRawU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.

Definition A_DB : Z := AddrAU.f_deflateBound.   (** deflateBound's entry *)

Definition adbA_geo (sp lo pv S : Z) : Prop :=
  lo + 16 <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - 16
  /\ 0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv)
  /\ 0 < S /\ S mod 8 = 0 /\ amem_rng S 5968 /\ (S + 5968 <= lo \/ sp <= S)
  /\ (pv + 112 <= S \/ S + 5968 <= pv) /\ AddrAU.img_hi <= S /\ AddrAU.img_hi <= pv /\ AddrAU.img_hi <= lo.

Definition adbA_fp (RNG : footprint) (sp pv S : Z) : Prop :=
  rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) /\ rng RNG (sp - 16) 16 /\ rng RNG pv 112 /\ rng RNG (shadow_of pv) 14
  /\ rng RNG S 5968 /\ rng RNG (shadow_of S) 746.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.

(** both: the walker's form of `neg` of an int (UBSan's |wrap| check compares it with `negw`'s) *)
Lemma adb_neg_mod : forall w, Z_to_bv 64 (0 - w mod 18446744073709551616) = Z_to_bv 64 (- w).
Proof.
  intros w. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. Z.div_mod_to_equations. lia.
Qed.

Lemma wz_res : forall x y, x = y -> Z_to_bv 64 x = Z_to_bv 64 (y mod 2 ^ 64).
Proof.
  intros x y ->. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64).
  rewrite Z.mod_mod by lia. reflexivity.
Qed.

(** a header string (when its pointer is set): its bytes and NUL, nonzero before, its shadow and footprint, placed
    apart from deflateBound's frame *)
Definition adbA_str (RNG : footprint) (m : word -> option byte) (sp p : Z) (bs : list byte) : Prop :=
  p <> 0 -> u8ro psegs m p (bs ++ [Z_to_bv 8 0]) /\ Forall (fun b => bv_unsigned b <> 0) bs /\ 0 < p
  /\ p + Z.of_nat (length bs) + 1 <= 2 ^ 47 /\ (p + Z.of_nat (length bs) + 1 <= sp - 16 \/ sp <= p)
  /\ shz psegs m p (Z.of_nat (length bs) + 1) /\ rng RNG p (Z.of_nat (length bs) + 1)
  /\ (forall j, 0 <= j <= Z.of_nat (length bs) -> rng RNG (Z.shiftr (p + j) 3 + 2147450880) 1).
(** the user gzip header deflateBound reads (gzhead = gh <> 0): extra, extra_len, name, comment, hcrc *)
Definition adbA_hdr (RNG : footprint) (m : word -> option byte) (sp gh ex xl nm : Z) (nbs : list byte) (cm : Z)
    (cbs : list byte) (hc : Z) : Prop :=
  0 < gh /\ gh mod 8 = 0 /\ gh + 80 <= 2 ^ 47 /\ (gh + 80 <= sp - 16 \/ sp <= gh)
  /\ ro_cells psegs m (gh + 24) [C8 (Z_to_bv 64 ex)] /\ 0 <= ex < 2 ^ 64
  /\ ro_cells psegs m (gh + 32) [C4 (Z_to_bv 64 xl)] /\ 0 <= xl < 2 ^ 32
  /\ ro_cells psegs m (gh + 40) [C8 (Z_to_bv 64 nm)] /\ 0 <= nm < 2 ^ 64
  /\ ro_cells psegs m (gh + 56) [C8 (Z_to_bv 64 cm)] /\ 0 <= cm < 2 ^ 64
  /\ ro_cells psegs m (gh + 68) [C4 (Z_to_bv 64 hc)] /\ -2 ^ 31 <= hc < 2 ^ 31
  /\ shz0 psegs m gh 80 /\ rng RNG gh 80 /\ rng RNG (shadow_of gh) 10
  /\ adbA_str RNG m sp nm nbs /\ adbA_str RNG m sp cm cbs
  /\ Z.of_nat (length nbs) + Z.of_nat (length cbs) < 2 ^ 30.

(** a fact on the memory before the frame store, carried to the memory after it *)
Lemma ro_cells_keepA : forall (m m' : word -> option byte) lo hi a cs, ro_cells psegs m a cs -> munch [(lo, hi)] m m' ->
  a + Z.of_nat (cells_size cs) <= lo \/ hi <= a -> ro_cells psegs m' a cs.
Proof.
  intros m m' lo hi a cs (WF & B) MU D. split; [exact WF|].
  eapply ShadowKitA.bytes_at_munch; [exact B| exact MU|].
  intros i Hi. rewrite (cells_bytes_length _ WF) in Hi. cbn [outside]. split; [lia| exact I].
Qed.
Lemma u8ro_keepA : forall (m m' : word -> option byte) lo hi a bs, u8ro psegs m a bs -> munch [(lo, hi)] m m' ->
  a + Z.of_nat (length bs) <= lo \/ hi <= a -> u8ro psegs m' a bs.
Proof.
  intros m m' lo hi a bs B MU D. unfold u8ro in *. eapply ShadowKitA.bytes_at_munch; [exact B| exact MU|].
  intros i Hi. cbn [outside]. split; [lia| exact I].
Qed.
(** a shadow byte of a range below 2^47 lies below the stack (HighMem) *)
Lemma sh_outA : forall P n sp j, 0 <= P -> 0 < n -> P + n <= 2 ^ 47 -> 17594333495296 <= sp + -16 ->
  (j < nshz P n)%nat -> outside [(sp + -16, sp)] (shadow_of P + Z.of_nat j).
Proof.
  intros P n sp j P0 N0 PH SL Hj. cbn [outside]. split; [| exact I].
  unfold nshz in Hj. apply Nat2Z.inj_lt in Hj. rewrite Z2Nat.id in Hj.
  2: { rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
  unfold shadow_of, SHB. rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
  Z.div_mod_to_equations. lia.
Qed.

(** an shz / shz0 fact on the memory before the frame store, after it *)
Lemma shz0_keep_stkA : forall (m m' : word -> option byte) sp P n, shz0 psegs m P n -> munch [(sp + -16, sp)] m m' ->
  0 <= P -> 0 < n -> P + n <= 2 ^ 47 -> 17594333495296 <= sp + -16 -> shz0 psegs m' P n.
Proof.
  intros m m' sp P n U MU P0 N0 PH SL. unfold shz0, u8ro in *. eapply ShadowKitA.bytes_at_munch; [exact U| exact MU|].
  intros i Hi. rewrite repeat_length in Hi. apply (sh_outA P n); lia.
Qed.
Lemma shz_keep_stkA : forall (m m' : word -> option byte) sp P n, shz psegs m P n -> munch [(sp + -16, sp)] m m' ->
  0 <= P -> 0 < n -> P + n <= 2 ^ 47 -> 17594333495296 <= sp + -16 -> shz psegs m' P n.
Proof.
  intros m m' sp P n (r & RL & U) MU P0 N0 PH SL. exists r. split; [exact RL|].
  unfold u8ro in *. eapply ShadowKitA.bytes_at_munch; [exact U| exact MU|].
  pose proof (nshz_pos P n P0 N0) as NP.
  intros i Hi. unfold shz_bytes in Hi. rewrite length_app, repeat_length in Hi. cbn [length] in Hi.
  apply (sh_outA P n); lia.
Qed.


(** a return (after ld ra ; addi sp ; ret and evtF_done): the continuation, all but a0's equation discharged *)
Local Ltac db_ret K RT :=
  eapply K; [ | eassumption | eassumption | eassumption
            | eapply A_dkitF.rt_cellsA_hiW; [exact RT | eassumption | eassumption |];
              repeat (apply Forall_cons; [cbn [fst]; lia|]); apply Forall_nil
            | eassumption ].

(* zlib 1.4 (                 ): deflateBound_z's sums saturate (`sltu ; neg ; or`). For sourceLen < 2^32 no sum
   wraps; [sat_toA v] turns the one Z.lor in the registers into the plain sum v (      's ZdRawU.sat_to, for evtF). *)
Local Ltac shr_factsA n :=
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.shr_le n 3 ltac:(lia) ltac:(lia)) as SQ3; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.shr_le n 5 ltac:(lia) ltac:(lia)) as SQ5;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.shr_le n 7 ltac:(lia) ltac:(lia)) as SQ7; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.shr_le n 8 ltac:(lia) ltac:(lia)) as SQ8;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.shr_le n 9 ltac:(lia) ltac:(lia)) as SQ9; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.shr_le n 11 ltac:(lia) ltac:(lia)) as SQ11;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.shr_le n 12 ltac:(lia) ltac:(lia)) as SQ12; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.shr_le n 14 ltac:(lia) ltac:(lia)) as SQ14;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.shr_le n 25 ltac:(lia) ltac:(lia)) as SQ25.
Local Ltac sat_sideA :=
  change 18446744073709551615 with (Z.ones 64); rewrite ?Z.land_ones by lia;
  change (2 ^ 64) with 18446744073709551616;
  repeat match goal with
         | |- context [?a mod 18446744073709551616] => rewrite (Z.mod_small a 18446744073709551616) by lia
         end;
  repeat match goal with
         | |- context [Z.b2z (?a <? ?b)] => replace (a <? b) with false by (symmetry; apply Z.ltb_ge; lia)
         end;
  change (Z.b2z false) with 0;
  rewrite ?Z.sub_0_r, ?Z.opp_0, ?Z.add_0_r, ?Z.add_0_l;
  rewrite ?Z.mod_0_l by lia; rewrite ?Z.land_0_l, ?Z.lor_0_l, ?Z.lor_0_r; lia.
Local Ltac sat_toA v :=
  lazymatch goal with |- evtF _ _ _ (MS ?r _ _ _ _ _ _) =>
    lazymatch r with
    | context [Z_to_bv 64 (Z.lor ?x ?y)] => replace (Z.lor x y) with v; [| sat_sideA ]
    end end.

(* zlib 1.4: the wrapper switch is on |wrap|: `sraw a3,a0,31 ; xor a0,a0,a3 ; subw t0,a0,a3`, in the stepper's form *)
Lemma lxor_ones64A : forall a, 0 <= a < 2 ^ 64 -> Z.lxor a 18446744073709551615 = 18446744073709551615 - a.
Proof.
  intros a Ha.
  assert (E : 18446744073709551615 - a = Z.lnot a mod 2 ^ 64).
  { unfold Z.lnot. change (2 ^ 64) with 18446744073709551616. Z.div_mod_to_equations. lia. }
  rewrite E. rewrite <- (Z.mod_small a (2 ^ 64)) at 1 by lia.
  change 18446744073709551615 with (Z.ones 64).
  apply Z.bits_inj'. intros k Hk. rewrite Z.lxor_spec.
  destruct (Z_lt_le_dec k 64) as [LK|GK].
  - rewrite !Z.mod_pow2_bits_low by lia. rewrite Z.ones_spec_low by lia. rewrite Z.lnot_spec by lia.
    destruct (Z.testbit a k); reflexivity.
  - rewrite !Z.mod_pow2_bits_high by lia. rewrite Z.ones_spec_high by lia. reflexivity.
Qed.

Lemma abs32A : forall w, -2 ^ 31 < w < 2 ^ 31 ->
  bv_swrap 32 (Z.lxor (w mod 18446744073709551616)
                 (bv_swrap 32 (Z.shiftr (bv_swrap 32 (w mod 18446744073709551616)) 31) mod 18446744073709551616)
               - bv_swrap 32 (Z.shiftr (bv_swrap 32 (w mod 18446744073709551616)) 31) mod 18446744073709551616)
  = Z.abs w.
Proof.
  intros w Hw.
  assert (SW : forall x, -2 ^ 31 <= x < 2 ^ 31 -> bv_swrap 32 (x mod 18446744073709551616) = x).
  { intros x Hx. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 32) with 4294967296.
    change (Z.div 4294967296 2) with 2147483648. Z.div_mod_to_equations. lia. }
  rewrite (SW w) by lia.
  destruct (Z_lt_le_dec w 0) as [N|P].
  - assert (E2 : Z.shiftr w 31 = -1)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 31) with 2147483648; Z.div_mod_to_equations; lia).
    rewrite E2. change (bv_swrap 32 (-1) mod 18446744073709551616) with 18446744073709551615.
    rewrite lxor_ones64A by (apply Z.mod_pos_bound; lia).
    rewrite (Z.abs_neq w) by lia.
    unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 32) with 4294967296.
    change (Z.div 4294967296 2) with 2147483648. Z.div_mod_to_equations. lia.
  - assert (E2 : Z.shiftr w 31 = 0) by (rewrite Z.shiftr_div_pow2 by lia; apply Z.div_small; lia).
    rewrite E2. change (bv_swrap 32 0 mod 18446744073709551616) with 0. rewrite Z.lxor_0_r, Z.sub_0_r.
    rewrite (SW w) by lia. rewrite Z.abs_eq by lia. reflexivity.
Qed.

Lemma abs32minA :
  bv_swrap 32 (Z.lxor (-2147483648 mod 18446744073709551616)
                 (bv_swrap 32 (Z.shiftr (bv_swrap 32 (-2147483648 mod 18446744073709551616)) 31)
                  mod 18446744073709551616)
               - bv_swrap 32 (Z.shiftr (bv_swrap 32 (-2147483648 mod 18446744073709551616)) 31)
                 mod 18446744073709551616) = -2147483648.
Proof. vm_compute. reflexivity. Qed.

Section Walk.
Context {rc : runConstT}.

(** ASan's slow-path test of a byte whose shadow byte is r: (x & 7) < r, signed, both small *)
Lemma blt_smallA : forall a b, 0 <= a < 8 -> 0 <= b < 8 -> a < b -> bv_lts (Z_to_bv 64 a) (Z_to_bv 64 b) = true.
Proof.
  intros a b Ha Hb L.
  assert (HA : a = 0 \/ a = 1 \/ a = 2 \/ a = 3 \/ a = 4 \/ a = 5 \/ a = 6 \/ a = 7) by lia.
  assert (HB : b = 0 \/ b = 1 \/ b = 2 \/ b = 3 \/ b = 4 \/ b = 5 \/ b = 6 \/ b = 7) by lia.
  destruct HA as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; destruct HB as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]];
    first [exfalso; lia | vm_compute; reflexivity].
Qed.

(** the header CRC's share: snez of the sign-extended hcrc, shifted left once *)
Lemma hcrc2A : forall hc, -2 ^ 31 <= hc < 2 ^ 31 ->
  Z.shiftl (Z.b2z (0 <? hc mod 18446744073709551616)) 1 = (if hc =? 0 then 0 else 2).
Proof.
  intros hc H. destruct (Z.eqb_spec hc 0) as [->|NE]; [reflexivity|].
  rewrite (proj2 (Z.ltb_lt 0 (hc mod 18446744073709551616))); [reflexivity|].
  pose proof (Z.mod_pos_bound hc 18446744073709551616 ltac:(lia)) as MB.
  destruct (Z.eq_dec (hc mod 18446744073709551616) 0) as [E|E]; [| lia].
  exfalso. apply NE. clear MB. Z.div_mod_to_equations. lia.
Qed.

(** one known byte as a one-byte read-only list *)
Lemma mrd_u8ro1 : forall (M : mem) a b, 0 <= a -> a + 1 <= 2 ^ 64 -> mrd psegs M (wa a) = Some b -> u8ro psegs M a [b].
Proof.
  intros M a b H0 H1 E. split; [lia|]. split; [cbn; lia|].
  intros [|i] Hi; [cbn; rewrite Z.add_0_r; exact E| cbn in Hi; lia].
Qed.

(** both image: the name loop (head + 0x278 .. exit + 0x2b0): count a NUL-terminated string's bytes, the NUL
    included; each byte behind UBSan's pointer check (t2 <> -1, t1 = -1) and ASan's 1-byte check (its shadow byte k:
    0, or the slow path's (x & 7) < k, in t4). RE-STATED against the ASan template (head + 0x244, pointer in t1, the
    byte in t2, the slow path in t3, exit + 0x278) *)
Lemma adb_loopN : forall (k : nat) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (Q : machine_state -> Prop) (M : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x8 x9 x11 x12 x13 x14 x15 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (p0 acc0 i : Z) (bs : list byte),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M p0 (bs ++ [Z_to_bv 8 0]) -> Forall (fun b => bv_unsigned b <> 0) bs ->
  (forall j, 0 <= j <= Z.of_nat (length bs) -> exists r,
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (Z.shiftr (p0 + j) 3 + 2147450880)) = Some (Z_to_bv 8 r) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.addr_ok (p0 + j) r) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG p0 (Z.of_nat (length bs) + 1) ->
  (forall j, 0 <= j <= Z.of_nat (length bs) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (Z.shiftr (p0 + j) 3 + 2147450880) 1) ->
  0 < p0 -> p0 + Z.of_nat (length bs) + 1 <= 2 ^ 47 -> 0 <= acc0 -> acc0 + Z.of_nat (length bs) + 1 < 2 ^ 63 ->
  0 <= i -> i + Z.of_nat k = Z.of_nat (length bs) ->
  (forall y28 y29 : word,
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 x2 x3 x4 (Z_to_bv 64 (acc0 + Z.of_nat (length bs) + 1)) (Z_to_bv 64 (-1))
                (Z_to_bv 64 (p0 + Z.of_nat (length bs) + 1)) x8 x9 (Z_to_bv 64 (p0 + Z.of_nat (length bs) + 1)) x11 x12 x13 x14 x15 x16
                (Z_to_bv 64 2147450880) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 x30 x31)
           F (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateBound_z + 0x2b0)) fc None M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 x2 x3 x4 (Z_to_bv 64 (acc0 + i)) (Z_to_bv 64 (-1)) (Z_to_bv 64 (p0 + i)) x8 x9 (Z_to_bv 64 (p0 + i)) x11 x12 x13 x14 x15
             x16 (Z_to_bv 64 2147450880) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateBound_z + 0x278)) fc None M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
Proof.
  induction k as [|k IH]; intros until bs; intros MI STR NZ SHR RS RSH P0 PH A0 AH I0 IK K.
  - (* the NUL *)
    assert (EI : i = Z.of_nat (length bs)) by lia. subst i.
    destruct (SHR (Z.of_nat (length bs)) ltac:(lia)) as (r & RDr & AOK).
    pose proof (RSH (Z.of_nat (length bs)) ltac:(lia)) as RSHi.
    assert (AR : 2147450880 <= Z.shiftr (p0 + Z.of_nat (length bs)) 3 + 2147450880 < 2 ^ 63)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    pose proof (mrd_u8ro1 M (Z.shiftr (p0 + Z.of_nat (length bs)) 3 + 2147450880) (Z_to_bv 8 r)
                  ltac:(lia) ltac:(lia) RDr) as U.
    pose proof (u8ro_read psegs M _ [Z_to_bv 8 r] 0 (Z_to_bv 8 r)
                  (wa (Z.shiftr (p0 + Z.of_nat (length bs)) 3 + 2147450880 + 0)) U eq_refl ltac:(lia) eq_refl) as RD.
    rewrite Z.add_0_r in RD.
    assert (R07 : 0 <= r <= 7) by (unfold addr_ok in AOK; lia).
    (* both + 0x278: beq t2,t1 -> unimp (the pointer is not -1) ; srl t3,a0,3 ; add t3,t3,a7 ; lb t3 = shadow *)
    zstep. brF_f KTa. clear KTa.
    zstep. zstep. zstep. rewrite (A_flag.sxb_small r) by lia.
    (* both + 0x28c: the byte itself, lbu t3 ; three increments ; bnez t3 (not taken: the NUL) ; j + 0x2b0 *)
    assert (BODY : forall y28' y29' : word,
      evtF psegs RNG Q
        (MS (mkR x1 x2 x3 x4 (Z_to_bv 64 (acc0 + Z.of_nat (length bs))) (Z_to_bv 64 (-1)) (Z_to_bv 64 (p0 + Z.of_nat (length bs)))
                 x8 x9 (Z_to_bv 64 (p0 + Z.of_nat (length bs))) x11 x12 x13 x14 x15 x16 (Z_to_bv 64 2147450880)
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28' y29' x30 x31)
            F (Z_to_bv 64 (AddrAU.f_deflateBound_z + 0x28c)) fc None M (seg_rom psegs))).
    { intros y28' y29'.
      pose proof (u8ro_read psegs M p0 (bs ++ [Z_to_bv 8 0]) (Z.of_nat (length bs)) (Z_to_bv 8 0)
                    (wa (p0 + Z.of_nat (length bs))) STR
                    ltac:(rewrite Nat2Z.id, nth_error_app2, Nat.sub_diag by lia; reflexivity) ltac:(lia) eq_refl) as RDB.
      zstep. zstep. zstep. zstep. zstep. brF_f B1. clear B1. zstep.
      replace (p0 + Z.of_nat (length bs) + 1) with (p0 + Z.of_nat (length bs) + 1) by reflexivity.
      apply K. }
    destruct (Z.eq_dec r 0) as [R0|R0].
    + subst r. zstep. brF_f B0. clear B0. apply BODY.
    + zstep. brF_t B0. clear B0. zstep.
      assert (LND : Z.land (p0 + Z.of_nat (length bs)) 7 = (p0 + Z.of_nat (length bs)) mod 8)
        by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
      unfold addr_ok in AOK. zstep. rewrite LND.
      pose proof (Z.mod_pos_bound (p0 + Z.of_nat (length bs)) 8 ltac:(lia)) as MB.
      rewrite (blt_smallA ((p0 + Z.of_nat (length bs)) mod 8) r ltac:(lia) ltac:(lia) ltac:(lia)).
      apply BODY.
  - (* a non-NUL byte: on with i + 1 *)
    assert (IL : (Z.to_nat i < length bs)%nat) by lia.
    destruct (nth_error (bs ++ [Z_to_bv 8 0]) (Z.to_nat i)) as [b|] eqn:NB.
    2: { apply nth_error_None in NB. rewrite length_app in NB. cbn in NB. lia. }
    assert (NBb : nth_error bs (Z.to_nat i) = Some b) by (rewrite nth_error_app1 in NB by lia; exact NB).
    assert (BNZ : bv_unsigned b <> 0) by (rewrite Forall_forall in NZ; apply NZ; eapply nth_error_In; exact NBb).
    pose proof (bv_unsigned_in_range 8 b) as BR. unfold bv_modulus in BR. cbn in BR.
    destruct (SHR i ltac:(lia)) as (r & RDr & AOK).
    pose proof (RSH i ltac:(lia)) as RSHi.
    assert (AR : 2147450880 <= Z.shiftr (p0 + i) 3 + 2147450880 < 2 ^ 63)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    pose proof (mrd_u8ro1 M (Z.shiftr (p0 + i) 3 + 2147450880) (Z_to_bv 8 r) ltac:(lia) ltac:(lia) RDr) as U.
    pose proof (u8ro_read psegs M _ [Z_to_bv 8 r] 0 (Z_to_bv 8 r)
                  (wa (Z.shiftr (p0 + i) 3 + 2147450880 + 0)) U eq_refl ltac:(lia) eq_refl) as RD.
    rewrite Z.add_0_r in RD.
    assert (R07 : 0 <= r <= 7) by (unfold addr_ok in AOK; lia).
    zstep. brF_f KTa. clear KTa.
    zstep. zstep. zstep. rewrite (A_flag.sxb_small r) by lia.
    assert (BODY : forall y28' y29' : word,
      evtF psegs RNG Q
        (MS (mkR x1 x2 x3 x4 (Z_to_bv 64 (acc0 + i)) (Z_to_bv 64 (-1)) (Z_to_bv 64 (p0 + i))
                 x8 x9 (Z_to_bv 64 (p0 + i)) x11 x12 x13 x14 x15 x16 (Z_to_bv 64 2147450880)
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28' y29' x30 x31)
            F (Z_to_bv 64 (AddrAU.f_deflateBound_z + 0x28c)) fc None M (seg_rom psegs))).
    { intros y28' y29'.
      pose proof (u8ro_read psegs M p0 (bs ++ [Z_to_bv 8 0]) i b (wa (p0 + i)) STR NB I0 eq_refl) as RDB.
      zstep. zstep. zstep. zstep. zstep. brF_t B1. clear B1.
      replace (p0 + i + 1) with (p0 + (i + 1)) by ring. replace (acc0 + i + 1) with (acc0 + (i + 1)) by ring.
      eapply (IH RNG Q M F fc); try eassumption; lia. }
    destruct (Z.eq_dec r 0) as [R0|R0].
    + subst r. zstep. brF_f B0. clear B0. apply BODY.
    + zstep. brF_t B0. clear B0. zstep.
      assert (LND : Z.land (p0 + i) 7 = (p0 + i) mod 8)
        by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
      unfold addr_ok in AOK. zstep. rewrite LND.
      pose proof (Z.mod_pos_bound (p0 + i) 8 ltac:(lia)) as MB.
      rewrite (blt_smallA ((p0 + i) mod 8) r ltac:(lia) ltac:(lia) ltac:(lia)).
      apply BODY.
Qed.

(** both image: the comment loop (head + 0x2d4 .. exit + 0x30c), as the name loop. RE-STATED against the ASan template
    (head + 0x298, exit + 0x2cc) *)
Lemma adb_loopC : forall (k : nat) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (Q : machine_state -> Prop) (M : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x8 x9 x11 x12 x13 x14 x15 x16 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (p0 acc0 i : Z) (bs : list byte),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M p0 (bs ++ [Z_to_bv 8 0]) -> Forall (fun b => bv_unsigned b <> 0) bs ->
  (forall j, 0 <= j <= Z.of_nat (length bs) -> exists r,
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa (Z.shiftr (p0 + j) 3 + 2147450880)) = Some (Z_to_bv 8 r) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.addr_ok (p0 + j) r) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG p0 (Z.of_nat (length bs) + 1) ->
  (forall j, 0 <= j <= Z.of_nat (length bs) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (Z.shiftr (p0 + j) 3 + 2147450880) 1) ->
  0 < p0 -> p0 + Z.of_nat (length bs) + 1 <= 2 ^ 47 -> 0 <= acc0 -> acc0 + Z.of_nat (length bs) + 1 < 2 ^ 63 ->
  0 <= i -> i + Z.of_nat k = Z.of_nat (length bs) ->
  (forall y28 y29 : word,
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 x2 x3 x4 (Z_to_bv 64 (acc0 + Z.of_nat (length bs) + 1)) (Z_to_bv 64 (-1))
                (Z_to_bv 64 (p0 + Z.of_nat (length bs) + 1)) x8 x9 (Z_to_bv 64 (p0 + Z.of_nat (length bs) + 1)) x11 x12 x13 x14 x15 x16
                (Z_to_bv 64 2147450880) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 x30 x31)
           F (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateBound_z + 0x30c)) fc None M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 x2 x3 x4 (Z_to_bv 64 (acc0 + i)) (Z_to_bv 64 (-1)) (Z_to_bv 64 (p0 + i)) x8 x9 (Z_to_bv 64 (p0 + i)) x11 x12 x13 x14 x15
             x16 (Z_to_bv 64 2147450880) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateBound_z + 0x2d4)) fc None M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
Proof.
  induction k as [|k IH]; intros until bs; intros MI STR NZ SHR RS RSH P0 PH A0 AH I0 IK K.
  - (* the NUL *)
    assert (EI : i = Z.of_nat (length bs)) by lia. subst i.
    destruct (SHR (Z.of_nat (length bs)) ltac:(lia)) as (r & RDr & AOK).
    pose proof (RSH (Z.of_nat (length bs)) ltac:(lia)) as RSHi.
    assert (AR : 2147450880 <= Z.shiftr (p0 + Z.of_nat (length bs)) 3 + 2147450880 < 2 ^ 63)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    pose proof (mrd_u8ro1 M (Z.shiftr (p0 + Z.of_nat (length bs)) 3 + 2147450880) (Z_to_bv 8 r)
                  ltac:(lia) ltac:(lia) RDr) as U.
    pose proof (u8ro_read psegs M _ [Z_to_bv 8 r] 0 (Z_to_bv 8 r)
                  (wa (Z.shiftr (p0 + Z.of_nat (length bs)) 3 + 2147450880 + 0)) U eq_refl ltac:(lia) eq_refl) as RD.
    rewrite Z.add_0_r in RD.
    assert (R07 : 0 <= r <= 7) by (unfold addr_ok in AOK; lia).
    (* both + 0x2d4: beq t2,t1 -> unimp (the pointer is not -1) ; srl t3,a0,3 ; add t3,t3,a7 ; lb t3 = shadow *)
    zstep. brF_f KTa. clear KTa.
    zstep. zstep. zstep. rewrite (A_flag.sxb_small r) by lia.
    (* both + 0x2e8: the byte itself, lbu t3 ; three increments ; bnez t3 (not taken: the NUL) ; j + 0x30c *)
    assert (BODY : forall y28' y29' : word,
      evtF psegs RNG Q
        (MS (mkR x1 x2 x3 x4 (Z_to_bv 64 (acc0 + Z.of_nat (length bs))) (Z_to_bv 64 (-1)) (Z_to_bv 64 (p0 + Z.of_nat (length bs)))
                 x8 x9 (Z_to_bv 64 (p0 + Z.of_nat (length bs))) x11 x12 x13 x14 x15 x16 (Z_to_bv 64 2147450880)
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28' y29' x30 x31)
            F (Z_to_bv 64 (AddrAU.f_deflateBound_z + 0x2e8)) fc None M (seg_rom psegs))).
    { intros y28' y29'.
      pose proof (u8ro_read psegs M p0 (bs ++ [Z_to_bv 8 0]) (Z.of_nat (length bs)) (Z_to_bv 8 0)
                    (wa (p0 + Z.of_nat (length bs))) STR
                    ltac:(rewrite Nat2Z.id, nth_error_app2, Nat.sub_diag by lia; reflexivity) ltac:(lia) eq_refl) as RDB.
      zstep. zstep. zstep. zstep. zstep. brF_f B1. clear B1. zstep.
      replace (p0 + Z.of_nat (length bs) + 1) with (p0 + Z.of_nat (length bs) + 1) by reflexivity.
      apply K. }
    destruct (Z.eq_dec r 0) as [R0|R0].
    + subst r. zstep. brF_f B0. clear B0. apply BODY.
    + zstep. brF_t B0. clear B0. zstep.
      assert (LND : Z.land (p0 + Z.of_nat (length bs)) 7 = (p0 + Z.of_nat (length bs)) mod 8)
        by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
      unfold addr_ok in AOK. zstep. rewrite LND.
      pose proof (Z.mod_pos_bound (p0 + Z.of_nat (length bs)) 8 ltac:(lia)) as MB.
      rewrite (blt_smallA ((p0 + Z.of_nat (length bs)) mod 8) r ltac:(lia) ltac:(lia) ltac:(lia)).
      apply BODY.
  - (* a non-NUL byte: on with i + 1 *)
    assert (IL : (Z.to_nat i < length bs)%nat) by lia.
    destruct (nth_error (bs ++ [Z_to_bv 8 0]) (Z.to_nat i)) as [b|] eqn:NB.
    2: { apply nth_error_None in NB. rewrite length_app in NB. cbn in NB. lia. }
    assert (NBb : nth_error bs (Z.to_nat i) = Some b) by (rewrite nth_error_app1 in NB by lia; exact NB).
    assert (BNZ : bv_unsigned b <> 0) by (rewrite Forall_forall in NZ; apply NZ; eapply nth_error_In; exact NBb).
    pose proof (bv_unsigned_in_range 8 b) as BR. unfold bv_modulus in BR. cbn in BR.
    destruct (SHR i ltac:(lia)) as (r & RDr & AOK).
    pose proof (RSH i ltac:(lia)) as RSHi.
    assert (AR : 2147450880 <= Z.shiftr (p0 + i) 3 + 2147450880 < 2 ^ 63)
      by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
    pose proof (mrd_u8ro1 M (Z.shiftr (p0 + i) 3 + 2147450880) (Z_to_bv 8 r) ltac:(lia) ltac:(lia) RDr) as U.
    pose proof (u8ro_read psegs M _ [Z_to_bv 8 r] 0 (Z_to_bv 8 r)
                  (wa (Z.shiftr (p0 + i) 3 + 2147450880 + 0)) U eq_refl ltac:(lia) eq_refl) as RD.
    rewrite Z.add_0_r in RD.
    assert (R07 : 0 <= r <= 7) by (unfold addr_ok in AOK; lia).
    zstep. brF_f KTa. clear KTa.
    zstep. zstep. zstep. rewrite (A_flag.sxb_small r) by lia.
    assert (BODY : forall y28' y29' : word,
      evtF psegs RNG Q
        (MS (mkR x1 x2 x3 x4 (Z_to_bv 64 (acc0 + i)) (Z_to_bv 64 (-1)) (Z_to_bv 64 (p0 + i))
                 x8 x9 (Z_to_bv 64 (p0 + i)) x11 x12 x13 x14 x15 x16 (Z_to_bv 64 2147450880)
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28' y29' x30 x31)
            F (Z_to_bv 64 (AddrAU.f_deflateBound_z + 0x2e8)) fc None M (seg_rom psegs))).
    { intros y28' y29'.
      pose proof (u8ro_read psegs M p0 (bs ++ [Z_to_bv 8 0]) i b (wa (p0 + i)) STR NB I0 eq_refl) as RDB.
      zstep. zstep. zstep. zstep. zstep. brF_t B1. clear B1.
      replace (p0 + i + 1) with (p0 + (i + 1)) by ring. replace (acc0 + i + 1) with (acc0 + (i + 1)) by ring.
      eapply (IH RNG Q M F fc); try eassumption; lia. }
    destruct (Z.eq_dec r 0) as [R0|R0].
    + subst r. zstep. brF_f B0. clear B0. apply BODY.
    + zstep. brF_t B0. clear B0. zstep.
      assert (LND : Z.land (p0 + i) 7 = (p0 + i) mod 8)
        by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
      unfold addr_ok in AOK. zstep. rewrite LND.
      pose proof (Z.mod_pos_bound (p0 + i) 8 ltac:(lia)) as MB.
      rewrite (blt_smallA ((p0 + i) mod 8) r ltac:(lia) ltac:(lia) ltac:(lia)).
      apply BODY.
Qed.

(** both image: RE-STATED against the ASan template (OLD/NEW row to             ,                  ): wrap is
    -2^31 < wrap (the both code traps at INT_MIN), and the return's x29 (t4) is the loops' (y29) *)
(**           speed split (AU port): adb_walkA's selection continuation SEL (deflateBound_z+0x330 to the return), lifted to a
    lemma so that adb_walkA's Qed stays under the 2 s gate; premises = the walk's context at that point, same names *)
Lemma adb_selA : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo S n : Z) (Q : machine_state -> Prop) (m m0 : mem)
    (wrap sst gh wb hb lvl ex xl nm cm hc : Z) (nbs cbs junk : list byte) (SVS wl : Z)
    (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x30 x31 y6 y7 y10 y13 y28 y29 : word),
  lo + 16 <= sp -> sp mod 16 = 0 -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp + -16 -> 0 <= lo ->
  0 < S -> S mod 8 = 0 -> (0 < S /\ S + 5968 <= 2 ^ 47) -> AddrAU.img_hi <= S ->
  rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> rng RNG (sp + -16) 16 -> rng RNG S 5968 -> rng RNG SVS 746 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m0 -> rt_cellsA m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m0 (S + 84) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 wb)] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m0 (S + 136) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 hb)] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m0 (S + 196) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 lvl)] ->
  u8ro psegs m0 SVS (repeat (Z_to_bv 8 0) 746) ->
  0 <= n < 2 ^ 32 -> 0 <= wb < 2 ^ 31 -> 0 <= hb < 2 ^ 31 -> -2 ^ 31 <= lvl < 2 ^ 31 ->
  (forall (m' : mem) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 : word),
     y10 = Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.dbound_res n (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.dwrap wrap sst gh ex xl nm nbs cm cbs hc) wb hb lvl) ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(sp - 16, sp)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo sp ->
     Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 y5 y6 y7 x8 x9 y10 y11 y12 y13 y14 y15 y16 y17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 x30 x31) F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
  Z.land S 7 = 0 -> (2147450880 <= SVS /\ SVS + 746 <= 17592186044416 + 2147450880) -> Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746 -> id (SVS = Z.shiftr S 3 + 2147450880) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(sp + -16, sp)] m m0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono psegs m m0 ->
  0 <= Z.shiftr n 3 <= n -> 0 <= Z.shiftr n 5 <= n -> 0 <= Z.shiftr n 7 <= n -> 0 <= Z.shiftr n 8 <= n -> 0 <= Z.shiftr n 9 <= n -> 0 <= Z.shiftr n 11 <= n -> 0 <= Z.shiftr n 12 <= n -> 0 <= Z.shiftr n 14 <= n -> 0 <= Z.shiftr n 25 <= n ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk psegs m0 lo (sp + -16) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m0 (sp + -16) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 (firstn 8 junk); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x1] ->
  0 <= wl < 2 ^ 33 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.dwrap wrap sst gh ex xl nm nbs cm cbs hc = wl ->
      evtF psegs RNG Q
        (MS (mkR x1 (Z_to_bv 64 (sp + -16)) x3 x4 (Z_to_bv 64 wl) y6 y7 x8 x9 y10 (Z_to_bv 64 n) (Z_to_bv 64 S) y13
                 (Z_to_bv 64 (n + Z.shiftr n 3 + (Z.shiftr n 8 + Z.shiftr n 9) + 4)) (Z_to_bv 64 (n + 7 + Z.shiftr n 5 + (Z.shiftr n 7 + Z.shiftr n 11)))
                 (Z_to_bv 64 (n + 7)) (Z_to_bv 64 2147450880)
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 x30 x31)
            F (Z_to_bv 64 (AddrAU.f_deflateBound_z + 0x330)) fc None m0 (seg_rom psegs)).
Proof.
  intros RNG F fc sp lo S n Q m m0 wrap sst gh wb hb lvl ex xl nm cm hc nbs cbs junk SVS wl
    x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x30 x31 y6 y7 y10 y13 y28 y29
    LO SP16 SPH SPL LO0 S0 S8 SR SI RIMG RSTK RS RSS MI RT CWB CHB CLV SZS NR WBR HBR LVR K S7 SSS HN744 ESVS MU WM
    SQ3 SQ5 SQ7 SQ8 SQ9 SQ11 SQ12 SQ14 SQ25 ST FR WLR WLE.
  unfold HIGHMEM_LO in SPL.   (* as the walk had it before SEL (l.517) *)
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M1 _) =>
      assert (CONS : ~ (wb = 15 /\ hb = 15) -> forall y6' y7' : word,
        evtF psegs RNG Q
          (MS (mkR x1 (Z_to_bv 64 (sp + -16)) x3 x4 (Z_to_bv 64 wl) y6' y7' x8 x9 (Z_to_bv 64 (S + 136)) (Z_to_bv 64 n)
                   (Z_to_bv 64 S) (Z_to_bv 64 wb)
                   (Z_to_bv 64 (n + Z.shiftr n 3 + (Z.shiftr n 8 + Z.shiftr n 9) + 4))
                   (Z_to_bv 64 (n + 7 + Z.shiftr n 5 + (Z.shiftr n 7 + Z.shiftr n 11)))
                   (Z_to_bv 64 (n + 7)) (Z_to_bv 64 2147450880)
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 x30 x31)
              F (Z_to_bv 64 (AddrAU.f_deflateBound_z + 0x3a4)) fc None M1 (seg_rom psegs)))
    end.
    { intros NT y6' y7'.
      (* srl a1,a0,3 ; add ; lb shadow(S + 136) ; bnez ; lw hash_bits ; bltu hash_bits, w_bits *)
      zstep. zstep. sh_atx ESVS SVS S (S + 136) 17. sh_rd SZS 17. zstep.
      replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
      zstep. if_false. zstep. rewrite (sx32_small hb) by lia. zstep.
      destruct (Z.lt_ge_cases hb wb) as [HW|HW].
      - (* + 0x398: mv a4,a5 ; add t0,a4,t0 ; sltu ; neg ; or (the saturating sum) ; ld ra ; add sp ; ret *)
        brF_t B1. clear B1. zstep. zstep. zstep. zstep. zstep.
        sat_toA ((n + 7 + Z.shiftr n 5 + (Z.shiftr n 7 + Z.shiftr n 11)) + wl).
        zstep. zstep. release_frame FR ST sp. zstep. apply evtF_done.
        try (match goal with |- context [Z_to_bv 64 (?a + 16)] => replace (a + 16) with sp by lia end).
        db_ret K RT.
        rewrite WLE, (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.dbound_res_store n wl wb hb lvl NT (or_introl HW)). apply wz_res.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.dbound_store. ring.
      - brF_f B1. clear B1.
        (* addi a0,a2,196 ; srl ; add ; lb shadow(S + 196) ; bnez ; lw level ; bnez *)
        zstep. zstep. zstep. sh_atx ESVS SVS S (S + 196) 24. sh_rd SZS 24. zstep.
        replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
        zstep. if_false. zstep. rewrite (sx32_small lvl) by lia. zstep.
        destruct (Z.eq_dec lvl 0) as [L0|L0].
        + brF_f B2. clear B2. zstep. zstep. zstep. zstep. zstep.
          sat_toA ((n + 7 + Z.shiftr n 5 + (Z.shiftr n 7 + Z.shiftr n 11)) + wl).
          zstep. zstep. release_frame FR ST sp. zstep. apply evtF_done.
          try (match goal with |- context [Z_to_bv 64 (?a + 16)] => replace (a + 16) with sp by lia end).
          db_ret K RT.
          rewrite WLE, (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.dbound_res_store n wl wb hb lvl NT (or_intror L0)). apply wz_res.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.dbound_store. ring.
        + (* + 0x39c: add t0,a4,t0 ; sltu ; neg ; or ; ld ra ; add sp ; ret *)
          brF_t B2. clear B2. zstep. zstep. zstep. zstep.
          sat_toA ((n + Z.shiftr n 3 + (Z.shiftr n 8 + Z.shiftr n 9) + 4) + wl).
          zstep. zstep. release_frame FR ST sp. zstep. apply evtF_done.
          try (match goal with |- context [Z_to_bv 64 (?a + 16)] => replace (a + 16) with sp by lia end).
          db_ret K RT.
          rewrite WLE, (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.dbound_res_fixed n wl wb hb lvl NT HW L0). apply wz_res.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.dbound_fixed. ring. }
    (* addi a0,a2,84 ; srl ; add ; lb shadow(S + 84) ; bnez ; lw w_bits ; li t1,15 ; addi a0,a2,136 ; bne *)
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 84) 10. sh_rd SZS 10. zstep.
    replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
    zstep. if_false. zstep. rewrite (sx32_small wb) by lia. zstep. zstep. zstep.
    destruct (Z.eq_dec wb 15) as [W15|W15].
    - brF_f B0. clear B0.
      (* srl t1,a0,3 ; add ; lb shadow(S + 136) ; bnez ; lw hash_bits ; li t2,15 ; bne *)
      zstep. zstep. sh_atx ESVS SVS S (S + 136) 17. sh_rd SZS 17. zstep.
      replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
      zstep. if_false. zstep. rewrite (sx32_small hb) by lia. zstep. zstep.
      destruct (Z.eq_dec hb 15) as [H15|H15].
      + brF_f B1. clear B1.
        (* the tight bound: three shifts, four adds ; sltu ; neg ; or (saturating) ; ld ra ; addi sp ; ret *)
        do 10 zstep.
        sat_toA (n + 7 + Z.shiftr n 12 + (Z.shiftr n 14 + Z.shiftr n 25) + wl).
        zstep. zstep. release_frame FR ST sp. zstep. apply evtF_done.
        try (match goal with |- context [Z_to_bv 64 (?a + 16)] => replace (a + 16) with sp by lia end).
        db_ret K RT.
        rewrite WLE, (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.dbound_res_tight n wl wb hb lvl W15 H15). apply wz_res. ring.
      + brF_t B1. clear B1. apply CONS. lia.
    - brF_t B0. clear B0. apply CONS. lia.
Qed.

(**           speed split (AU port): adb_walkA's continuation TAIL (deflateStateCheck passed, deflateBound_z+0x140: the |wrap|
    switch, the user header and its loops, the wrapper lengths, each ending in SEL), lifted to a lemma so that adb_walkA's Qed
    stays under the 2 s gate; premises = the walk's context at that point (same names), SEL as a premise *)
Lemma adb_tailA : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S n : Z) (Q : machine_state -> Prop) (m m0 : mem)
    (za zf st wrap sst gh wb hb lvl ex xl nm cm hc : Z) (nbs cbs junk : list byte) (SVP SVS : Z)
    (x1 x3 x4 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 y6 y13 : word),
  lo + 16 <= sp -> sp mod 16 = 0 -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp + -16 ->
  0 < pv -> pv mod 8 = 0 -> id (amem_rng pv 112) -> id (pv + 112 <= lo \/ sp <= pv) ->
  0 < S -> S mod 8 = 0 -> id (amem_rng S 5968) -> id (S + 5968 <= lo \/ sp <= S) -> id (pv + 112 <= S \/ S + 5968 <= pv) ->
  AddrAU.img_hi <= S -> AddrAU.img_hi <= pv -> AddrAU.img_hi <= lo ->
  rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> rng RNG (sp + -16) 16 -> rng RNG pv 112 -> rng RNG SVP 14 ->
  rng RNG S 5968 -> rng RNG SVS 746 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv psegs m0 -> rt_cellsA m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m0 (pv + 56) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 S); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 za); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 zf)] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m0 S [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pv); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 st)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m0 (S + 48) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 wrap)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m0 (S + 56) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 gh)] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m0 (S + 84) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 wb)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m0 (S + 136) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 hb)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m0 (S + 172) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 sst)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m0 (S + 196) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 lvl)] ->
  u8ro psegs m0 SVP (repeat (Z_to_bv 8 0) 14) -> u8ro psegs m0 SVS (repeat (Z_to_bv 8 0) 746) ->
  0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 -> 0 <= n < 2 ^ 32 -> -2 ^ 31 < wrap < 2 ^ 31 -> 0 <= sst < 2 ^ 31 -> 0 <= gh < 2 ^ 64 ->
  0 <= wb < 2 ^ 31 -> 0 <= hb < 2 ^ 31 -> -2 ^ 31 <= lvl < 2 ^ 31 ->
  (Z.abs wrap = 2 -> gh <> 0 -> adbA_hdr RNG m sp gh ex xl nm nbs cm cbs hc) ->
  (forall (m' : mem) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 : word),
     y10 = Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.dbound_res n (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.dwrap wrap sst gh ex xl nm nbs cm cbs hc) wb hb lvl) ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(sp - 16, sp)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo sp ->
     Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 y5 y6 y7 x8 x9 y10 y11 y12 y13 y14 y15 y16 y17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 x30 x31) F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
  Z.land pv 7 = 0 -> Z.land S 7 = 0 -> 0 <= lo -> (0 < pv /\ pv + 112 <= 2 ^ 47) -> (0 < S /\ S + 5968 <= 2 ^ 47) ->
  (2147450880 <= SVP /\ SVP + 14 <= 17592186044416 + 2147450880) -> (2147450880 <= SVS /\ SVS + 746 <= 17592186044416 + 2147450880) ->
  Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14 -> Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746 ->
  id (SVP = Z.shiftr pv 3 + 2147450880) -> id (SVS = Z.shiftr S 3 + 2147450880) -> -2 ^ 31 <= st < 2 ^ 31 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(sp + -16, sp)] m m0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono psegs m m0 ->
  0 <= Z.shiftr n 3 <= n -> 0 <= Z.shiftr n 5 <= n -> 0 <= Z.shiftr n 7 <= n -> 0 <= Z.shiftr n 8 <= n -> 0 <= Z.shiftr n 9 <= n -> 0 <= Z.shiftr n 11 <= n -> 0 <= Z.shiftr n 12 <= n -> 0 <= Z.shiftr n 14 <= n -> 0 <= Z.shiftr n 25 <= n ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk psegs m0 lo (sp + -16) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m0 (sp + -16) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 (firstn 8 junk); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x1] ->
    (forall (wl : Z) (y6 y7 y10 y13 y28 y29 : word), 0 <= wl < 2 ^ 33 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.dwrap wrap sst gh ex xl nm nbs cm cbs hc = wl ->
      evtF psegs RNG Q
        (MS (mkR x1 (Z_to_bv 64 (sp + -16)) x3 x4 (Z_to_bv 64 wl) y6 y7 x8 x9 y10 (Z_to_bv 64 n) (Z_to_bv 64 S) y13
                 (Z_to_bv 64 (n + Z.shiftr n 3 + (Z.shiftr n 8 + Z.shiftr n 9) + 4)) (Z_to_bv 64 (n + 7 + Z.shiftr n 5 + (Z.shiftr n 7 + Z.shiftr n 11)))
                 (Z_to_bv 64 (n + 7)) (Z_to_bv 64 2147450880)
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 x30 x31)
            F (Z_to_bv 64 (AddrAU.f_deflateBound_z + 0x330)) fc None m0 (seg_rom psegs))) ->
      evtF psegs RNG Q
        (MS (mkR x1 (Z_to_bv 64 (sp + -16)) x3 x4 (Z_to_bv 64 (SVP + 7)) y6 x7 x8 x9 (Z_to_bv 64 st) (Z_to_bv 64 n)
                 (Z_to_bv 64 (pv + 56)) y13
                 (Z_to_bv 64 (n + Z.shiftr n 3 + (Z.shiftr n 8 + Z.shiftr n 9) + 4))
                 (Z_to_bv 64 (n + 7 + Z.shiftr n 5 + (Z.shiftr n 7 + Z.shiftr n 11)))
                 (Z_to_bv 64 (n + 7)) (Z_to_bv 64 2147450880)
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (AddrAU.f_deflateBound_z + 0x140)) fc None m0 (seg_rom psegs)).
Proof.
  intros RNG F fc sp lo pv S n Q m m0 za zf st wrap sst gh wb hb lvl ex xl nm cm hc nbs cbs junk SVP SVS
    x1 x3 x4 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 y6 y13
    LO SP16 SPH SPL PV0 PV8 PVM PVA S0 S8 SM SA PS SI PI LI RIMG RSTK RPV RPVS RS RSS MI RT
    ZS SC CWR CGZ CWB CHB CSS CLV SZP SZS ZA ZF NR WRR SSR GHR WBR HBR LVR HDR K PV7 S7 LO0 PVR SR SPS SSS HN14 HN744
    ESVP ESVS STR MU WM SQ3 SQ5 SQ7 SQ8 SQ9 SQ11 SQ12 SQ14 SQ25 ST FR SEL.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.   (* as the walk had them before TAIL (l.517) *)
    (* both + 0x188: the two |wrap| paths meet here, t0 = |wrap|, a0 and a3 the paths' own *)
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M0 _) =>
      assert (JOIN : forall j10 j13 : word,
        evtF psegs RNG Q
          (MS (mkR x1 (Z_to_bv 64 (sp + -16)) x3 x4 (Z_to_bv 64 (Z.abs wrap)) y6 x7 x8 x9 j10 (Z_to_bv 64 n)
                   (Z_to_bv 64 S) j13
                   (Z_to_bv 64 (n + Z.shiftr n 3 + (Z.shiftr n 8 + Z.shiftr n 9) + 4))
                   (Z_to_bv 64 (n + 7 + Z.shiftr n 5 + (Z.shiftr n 7 + Z.shiftr n 11)))
                   (Z_to_bv 64 (n + 7)) (Z_to_bv 64 2147450880)
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (Z_to_bv 64 (AddrAU.f_deflateBound_z + 0x188)) fc None M0 (seg_rom psegs)))
    end.
    2: {
    (* lbu shadow(pv + 56) ; bnez ; ld state ; both: beqz -> unimp ; and a0,a2,7 ; bnez -> unimp ;
       addi a0,a2,48 ; srl ; add ; lb shadow(S + 48) ; bnez ; lw t0 = wrap *)
    sh_rd SZP 7. zstep. zstep. if_false. zstep.
    zstep. brF_f KTc. clear KTc. zstep. zstep. brF_f KTd. clear KTd.
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 48) 6. sh_rd SZS 6. zstep.
    replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
    zstep. if_false. zstep. rewrite (sx32_small wrap) by lia.
    (* both + 0x170: bgez t0 ; neg a0,t0 ; negw a3,t0 ; mv t0,a0 ; bne a3,a0 -> unimp (UBSan) ; + 0x184: sext.w t0,t0 *)
    zstep.
    destruct (Z_lt_le_dec wrap 0) as [WN|WP].
    - brF_f K5. clear K5.
      zstep. rewrite (adb_neg_mod wrap). zstep. rewrite (swrap_negw_mod wrap) by lia.
      zstep. zstep. brF_f KTe. clear KTe.
      replace (Z_to_bv 64 (- wrap)) with (Z_to_bv 64 (Z.abs wrap)) by (f_equal; lia).
      zstep. rewrite swrap32_id by lia. rewrite (Z.add_0_r (Z.abs wrap)).
      apply JOIN.
    - brF_t K5. clear K5.
      replace (Z_to_bv 64 wrap) with (Z_to_bv 64 (Z.abs wrap)) by (f_equal; lia).
      zstep. rewrite swrap32_id by lia. rewrite (Z.add_0_r (Z.abs wrap)).
      apply JOIN. }
    intros j10 j13.
    (* both + 0x188: beqz t0 *)
    zstep.
    destruct (Z.eq_dec (Z.abs wrap) 0) as [A0|A0].
    - brF_t B0. clear B0. rewrite A0. apply (SEL 0); [lia|].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.dwrap, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.dwrap_nohdr. rewrite A0. reflexivity.
    - brF_f B0. clear B0. zstep. zstep.
      destruct (Z.eq_dec (Z.abs wrap) 2) as [A2|A2].
      + brF_t B1. clear B1.
        (* addi a0,a2,56 ; srl ; add ; lbu shadow(S + 56) ; bnez ; ld gzhead ; beqz *)
        zstep. zstep. zstep. sh_atx ESVS SVS S (S + 56) 7. sh_rd SZS 7. zstep. zstep. if_false. zstep. zstep.
        destruct (Z.eq_dec gh 0) as [G0|G0].
        { brF_t B2. clear B2. subst gh. zstep. zstep. apply (SEL 18); [lia|].
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.dwrap, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.dwrap_nohdr. rewrite A2. reflexivity. }
        brF_f B2. clear B2.
        (* ==== the user gzip header (+ 0x1c8): its facts after the frame store ==== *)
        destruct (HDR A2 G0) as (H0 & H8 & H47 & HSA & CEX & EXR & CXL & XLR & CNM & NMR & CCM & CMR & CHC & HCR
                                      & HSZ & RH & RHS & SNM & SCM & LNS).
        clear HDR.
        (* both + 0x1f0: and a0,a3,7 ; bnez -> unimp (the header is 8-aligned) *)
        pose proof (land7_mod8 gh ltac:(lia) H8) as G7.
        zstep. zstep. brF_f KTf. clear KTf.
        pose proof (ro_cells_keepA m m0 _ _ _ _ CEX MU ltac:(cbn [cells_size csize Z.of_nat]; lia)) as CEX'.
        pose proof (ro_cells_keepA m m0 _ _ _ _ CXL MU ltac:(cbn [cells_size csize Z.of_nat]; lia)) as CXL'.
        pose proof (ro_cells_keepA m m0 _ _ _ _ CNM MU ltac:(cbn [cells_size csize Z.of_nat]; lia)) as CNM'.
        pose proof (ro_cells_keepA m m0 _ _ _ _ CCM MU ltac:(cbn [cells_size csize Z.of_nat]; lia)) as CCM'.
        pose proof (ro_cells_keepA m m0 _ _ _ _ CHC MU ltac:(cbn [cells_size csize Z.of_nat]; lia)) as CHC'.
        pose proof (shz0_keep_stkA m m0 sp gh 80 HSZ MU ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as HSZ'.
        clear CEX CXL CNM CCM CHC HSZ.
        unfold shz0 in HSZ'. rewrite (nshz_al gh 80) in HSZ' by (clear - H0 H8; Z.div_mod_to_equations; lia).
        change (Z.to_nat (80 / 8)) with 10%nat in HSZ'.
        unfold shadow_of, SHB in HSZ', RHS.
        assert (SGS : 2147450880 <= Z.shiftr gh 3 + 2147450880 /\ Z.shiftr gh 3 + 2147450880 + 10 <= 17592186044416 + 2147450880)
          by (clear - H0 H47; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
        assert (HN10 : Z.of_nat (length (repeat (Z_to_bv 8 0) 10)) = 10) by (rewrite repeat_length; reflexivity).
        set (SVG := Z.shiftr gh 3 + 2147450880) in *.
        assert (ESVG : id (SVG = Z.shiftr gh 3 + 2147450880)) by reflexivity. clearbody SVG.
        hide HSA.
        (* both + 0x254 (ASan + 0x224): the name, with the wrapper length so far in t0 *)
        assert (NAMEP : forall (w : Z) (y6' y10' : word),
          w = 18 + (if ex =? 0 then 0 else (xl + 2) mod 2 ^ 32) ->
          evtF psegs RNG Q
            (MS (mkR x1 (Z_to_bv 64 (sp + -16)) x3 x4 (Z_to_bv 64 w) y6' x7 x8 x9 y10' (Z_to_bv 64 n) (Z_to_bv 64 S)
                     (Z_to_bv 64 gh) (Z_to_bv 64 (n + Z.shiftr n 3 + (Z.shiftr n 8 + Z.shiftr n 9) + 4))
                     (Z_to_bv 64 (n + 7 + Z.shiftr n 5 + (Z.shiftr n 7 + Z.shiftr n 11)))
                     (Z_to_bv 64 (n + 7)) (Z_to_bv 64 2147450880) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                F (Z_to_bv 64 (AddrAU.f_deflateBound_z + 0x254)) fc None m0 (seg_rom psegs))).
        { intros w y6' y10' EW.
          assert (WR : 18 <= w <= 18 + 2 ^ 32)
            by (rewrite EW; destruct (ex =? 0); pose proof (Z.mod_pos_bound (xl + 2) (2 ^ 32) ltac:(lia)); lia).
          (* both + 0x2b0 (ASan + 0x278): the comment, with t0 = w + the name's share; t4 the name loop's *)
          assert (COMMP : forall (w2 : Z) (y6'' y7'' y10'' y28'' y29'' : word),
            w2 = w + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.gz_strl nm nbs ->
            evtF psegs RNG Q
              (MS (mkR x1 (Z_to_bv 64 (sp + -16)) x3 x4 (Z_to_bv 64 w2) y6'' y7'' x8 x9 y10'' (Z_to_bv 64 n)
                       (Z_to_bv 64 S) (Z_to_bv 64 gh) (Z_to_bv 64 (n + Z.shiftr n 3 + (Z.shiftr n 8 + Z.shiftr n 9) + 4))
                       (Z_to_bv 64 (n + 7 + Z.shiftr n 5 + (Z.shiftr n 7 + Z.shiftr n 11)))
                       (Z_to_bv 64 (n + 7)) (Z_to_bv 64 2147450880) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28'' y29'' x30 x31)
                  F (Z_to_bv 64 (AddrAU.f_deflateBound_z + 0x2b0)) fc None m0 (seg_rom psegs))).
          { intros w2 y6'' y7'' y10'' y28'' y29'' EW2.
            assert (W2R : w <= w2 <= w + 2 ^ 30) by (rewrite EW2; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.gz_strl; destruct (nm =? 0); lia).
            (* both + 0x30c (ASan + 0x2cc): the header CRC, with t0 = w2 + the comment's share *)
            assert (HCP : forall (w3 : Z) (z6 z7 z10 z28 z29 : word),
              w3 = w2 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.gz_strl cm cbs ->
              evtF psegs RNG Q
                (MS (mkR x1 (Z_to_bv 64 (sp + -16)) x3 x4 (Z_to_bv 64 w3) z6 z7 x8 x9 z10 (Z_to_bv 64 n)
                         (Z_to_bv 64 S) (Z_to_bv 64 gh)
                         (Z_to_bv 64 (n + Z.shiftr n 3 + (Z.shiftr n 8 + Z.shiftr n 9) + 4))
                         (Z_to_bv 64 (n + 7 + Z.shiftr n 5 + (Z.shiftr n 7 + Z.shiftr n 11)))
                         (Z_to_bv 64 (n + 7)) (Z_to_bv 64 2147450880) x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 z28 z29 x30 x31)
                    F (Z_to_bv 64 (AddrAU.f_deflateBound_z + 0x30c)) fc None m0 (seg_rom psegs))).
            { intros w3 z6 z7 z10 z28 z29 EW3.
              assert (W3R : w2 <= w3 <= w2 + 2 ^ 30) by (rewrite EW3; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.gz_strl; destruct (cm =? 0); lia).
              (* addi a0,a3,68 ; srl a3,a0,3 ; add ; lb shadow(gh + 68) ; bnez ; lw hcrc ; snez ; slli 1 ; add t0 *)
              zstep. zstep. zstep. sh_atx ESVG SVG gh (gh + 68) 8. sh_rd HSZ' 8. zstep.
              replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
              zstep. if_false. zstep. rewrite (sx32_small hc) by lia.
              destruct (Z.eq_dec hc 0) as [H0c|H0c].
              - subst hc. zstep. zstep. zstep.
                replace (Z.shiftl (Z.b2z (0 <? 0)) 1) with 0 by reflexivity.
                apply (SEL (w3 + 0)); [lia|].
                unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.dwrap, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.dwrap_hdr. rewrite A2, (proj2 (Z.eqb_neq gh 0) G0).
                change (2 =? 2) with true. change (0 =? 0) with true. cbn [andb negb].
                rewrite EW3, EW2, EW. ring.
              - zstep. zstep. zstep.
                rewrite (hcrc2A hc HCR).
                apply (SEL (w3 + (if hc =? 0 then 0 else 2))); [destruct (hc =? 0); lia|].
                unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.dwrap, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.dwrap_hdr. rewrite A2, (proj2 (Z.eqb_neq gh 0) G0).
                change (2 =? 2) with true. cbn [andb negb].
                rewrite EW3, EW2, EW. ring. }
            (* addi a0,a3,56 ; srl t1 ; add ; lbu shadow(gh + 56) ; bnez ; ld comment ; beqz *)
            zstep. zstep. zstep. sh_atx ESVG SVG gh (gh + 56) 7. sh_rd HSZ' 7. zstep. zstep. if_false. zstep. zstep.
            destruct (Z.eq_dec cm 0) as [C0|C0].
            - brF_t B5. clear B5. apply (HCP w2). subst cm. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.gz_strl. rewrite Z.eqb_refl. ring.
            - brF_f B5. clear B5.
              destruct (SCM C0) as (Uc & NZc & P0c & PHc & PSAc & SZc & RSc & RSHc).
              pose proof (u8ro_keepA m m0 _ _ _ _ Uc MU ltac:(rewrite length_app; cbn [length]; lia)) as Uc'.
              pose proof (shz_keep_stkA m m0 sp cm _ SZc MU ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as SZc'.
              assert (SHRc : forall j, 0 <= j <= Z.of_nat (length cbs) -> exists r,
                         mrd psegs m0 (wa (Z.shiftr (cm + j) 3 + 2147450880)) = Some (Z_to_bv 8 r) /\ addr_ok (cm + j) r).
              { intros j Hj.
                destruct (shz_read psegs m0 cm (Z.of_nat (length cbs) + 1) (cm + j) ltac:(lia) ltac:(lia) ltac:(lia) SZc'
                            ltac:(lia)) as (r & Rr & Ar).
                exists r. split; [| exact Ar]. unfold shadow_of, SHB in Rr. exact Rr. }
              (* both: li t1,-1 ; mv a0,t2 *)
              zstep. zstep.
              replace (Z_to_bv 64 w2) with (Z_to_bv 64 (w2 + 0)) by (rewrite Z.add_0_r; reflexivity).
              replace (Z_to_bv 64 cm) with (Z_to_bv 64 (cm + 0)) by (rewrite Z.add_0_r; reflexivity).
              eapply (adb_loopC (length cbs) RNG Q m0 F fc);
                [exact MI | exact Uc' | exact NZc | exact SHRc | exact RSc | exact RSHc | lia | lia | lia | lia | lia | lia |].
              intros y28 y29. apply (HCP (w2 + Z.of_nat (length cbs) + 1)).
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.gz_strl. rewrite (proj2 (Z.eqb_neq cm 0) C0). ring. }
          (* addi a0,a3,40 ; srl t1 ; add ; lbu shadow(gh + 40) ; bnez ; ld name ; beqz *)
          zstep. zstep. zstep. sh_atx ESVG SVG gh (gh + 40) 5. sh_rd HSZ' 5. zstep. zstep. if_false. zstep. zstep.
          destruct (Z.eq_dec nm 0) as [N0|N0].
          - brF_t B4. clear B4. apply (COMMP w). subst nm. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.gz_strl. rewrite Z.eqb_refl. ring.
          - brF_f B4. clear B4.
            destruct (SNM N0) as (U & NZ & P0n & PHn & PSA & SZn & RSn & RSHn).
            pose proof (u8ro_keepA m m0 _ _ _ _ U MU ltac:(rewrite length_app; cbn [length]; lia)) as U'.
            pose proof (shz_keep_stkA m m0 sp nm _ SZn MU ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as SZn'.
            assert (SHR : forall j, 0 <= j <= Z.of_nat (length nbs) -> exists r,
                       mrd psegs m0 (wa (Z.shiftr (nm + j) 3 + 2147450880)) = Some (Z_to_bv 8 r) /\ addr_ok (nm + j) r).
            { intros j Hj.
              destruct (shz_read psegs m0 nm (Z.of_nat (length nbs) + 1) (nm + j) ltac:(lia) ltac:(lia) ltac:(lia) SZn'
                          ltac:(lia)) as (r & Rr & Ar).
              exists r. split; [| exact Ar]. unfold shadow_of, SHB in Rr. exact Rr. }
            (* both: li t1,-1 ; mv a0,t2 *)
            zstep. zstep.
            replace (Z_to_bv 64 w) with (Z_to_bv 64 (w + 0)) by (rewrite Z.add_0_r; reflexivity).
            replace (Z_to_bv 64 nm) with (Z_to_bv 64 (nm + 0)) by (rewrite Z.add_0_r; reflexivity).
            eapply (adb_loopN (length nbs) RNG Q m0 F fc);
              [exact MI | exact U' | exact NZ | exact SHR | exact RSn | exact RSHn | lia | lia | lia | lia | lia | lia |].
            intros y28 y29. apply (COMMP (w + Z.of_nat (length nbs) + 1)).
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.gz_strl. rewrite (proj2 (Z.eqb_neq nm 0) N0). ring. }
        (* addi a0,a3,24 ; srl t0 ; add ; lbu shadow(gh + 24) ; bnez ; ld extra ; beqz *)
        zstep. zstep. zstep. sh_atx ESVG SVG gh (gh + 24) 3. sh_rd HSZ' 3. zstep. zstep. if_false. zstep. zstep.
        destruct (Z.eq_dec ex 0) as [EX0|EX0].
        * brF_t B3. clear B3. zstep. apply (NAMEP 18). subst ex. reflexivity.
        * brF_f B3. clear B3.
          (* addi a0,a3,32 ; srl ; add ; lb shadow(gh + 32) ; bnez ; lw extra_len ; +2 ; zext32 ; + 18 ; j *)
          zstep. zstep. zstep. sh_atx ESVG SVG gh (gh + 32) 4. sh_rd HSZ' 4. zstep.
          replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
          zstep. if_false. zstep. zstep. zstep. zstep. zstep. zstep.
          rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.sx32_add2_lo32 xl XLR).
          apply (NAMEP ((xl + 2) mod 2 ^ 32 + 18)). rewrite (proj2 (Z.eqb_neq ex 0) EX0). ring.
      + brF_f B1. clear B1. zstep. zstep.
        destruct (Z.eq_dec (Z.abs wrap) 1) as [A1|A1].
        * brF_f B2. clear B2.
          (* addi a0,a2,172 ; srl ; add ; lb shadow(S + 172) ; bnez ; lw strstart ; beqz *)
          zstep. zstep. zstep. sh_atx ESVS SVS S (S + 172) 21. sh_rd SZS 21. zstep.
          replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
          zstep. if_false. zstep. rewrite (sx32_small sst) by lia. zstep.
          destruct (Z.eq_dec sst 0) as [Z0|Z0].
          -- (* beqz taken -> + 0x218: li t0,6 ; j *)
             brF_t B3. clear B3. subst sst. zstep. zstep. apply (SEL 6); [lia|].
             unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.dwrap, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.dwrap_nohdr. rewrite A1. reflexivity.
          -- (* li t0,10 ; j *)
             brF_f B3. clear B3. zstep. zstep. apply (SEL 10); [lia|].
             unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.dwrap, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.dwrap_nohdr. rewrite A1, (proj2 (Z.eqb_neq sst 0) Z0). reflexivity.
        * (* bne taken -> + 0x210: li t0,18 ; j (zlib 1.4: the default is 18) *)
          brF_t B2. clear B2. zstep. zstep. apply (SEL 18); [lia|].
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.dwrap, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.dwrap_nohdr. rewrite (proj2 (Z.eqb_neq (Z.abs wrap) 0) A0),
            (proj2 (Z.eqb_neq (Z.abs wrap) 1) A1), (proj2 (Z.eqb_neq (Z.abs wrap) 2) A2). reflexivity.
Qed.

Lemma adb_walkA : forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S n : Z)
    (Q : machine_state -> Prop) (m : mem) (za zf st wrap sst gh wb hb lvl ex xl nm cm hc : Z) (nbs cbs : list byte)
    (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  adbA_geo sp lo pv S -> adbA_fp RNG sp pv S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 56) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 S); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 za); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 zf)] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 pv); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 st)] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 48) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 wrap)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 56) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 gh)] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 84) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 wb)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 136) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 hb)] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 172) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 sst)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 196) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (Z_to_bv 64 lvl)] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv 112 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m S 5968 ->
  0 < za < 2 ^ 64 -> 0 < zf < 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_drkStmt.drk_status_ok st -> 0 <= n < 2 ^ 32 ->
  -2 ^ 31 < wrap < 2 ^ 31 -> 0 <= sst < 2 ^ 31 -> 0 <= gh < 2 ^ 64 -> 0 <= wb < 2 ^ 31 -> 0 <= hb < 2 ^ 31
  -> -2 ^ 31 <= lvl < 2 ^ 31 ->
  (Z.abs wrap = 2 -> gh <> 0 -> adbA_hdr RNG m sp gh ex xl nm nbs cm cbs hc) ->
  (forall (m' : mem) (y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 : word),
     y10 = Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.dbound_res n (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.dwrap wrap sst gh ex xl nm nbs cm cbs hc) wb hb lvl) ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(sp - 16, sp)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo sp ->
     Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 y5 y6 y7 x8 x9 y10 y11 y12 y13 y14 y15 y16 y17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 x30 x31) F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 n) x12 x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 A_DB) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
Proof.
  intros RNG F fc sp lo pv S n Q m za zf st wrap sst gh wb hb lvl ex xl nm cm hc nbs cbs x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17
    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 GEO FP ST MI RT ZS SC CWR CGZ CWB CHB CSS CLV SZP SZS
    ZA ZF SOK NR WRR SSR GHR WBR HBR LVR HDR K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & PI & LI).
  (* both: the facts the inserted alignment checks close on (`strm & 7`, `state & 7`) *)
  pose proof (land7_mod8 pv ltac:(lia) PV8) as PV7. pose proof (land7_mod8 S ltac:(lia) S8) as S7.
  hide PVA. hide SA. hide PS.
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold A_DB in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  hide PVM. hide SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (clear - PV0 PV8; Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 5968) in SZS by (clear - S0 S8; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (5968 / 8)) with 746%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS. unfold SHB in SZP, SZS, RPVS, RSS, SHV.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (unhide PVM; clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (unhide SM; clear - S0 SM; lia).
  assert (SPS : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17592186044416 + 2147450880)
    by (clear - PVR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSS : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 746 <= 17592186044416 + 2147450880)
    by (clear - SR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN744 : Z.of_nat (length (repeat (Z_to_bv 8 0) 746)) = 746) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (STR : -2 ^ 31 <= st < 2 ^ 31) by (unfold drk_status_ok in SOK; cbn [In] in SOK; clear - SOK; lia).
  pose proof (munch_refl [(sp - 16, sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  shr_factsA n.
  (* zlib 1.4: deflateBound is `j deflateBound_z` *)
  zstep.
  (* addi sp,-16 ; sd ra *)
  zstep. carve_frame 16%nat ST. unhide PVA. unhide SA. zstep. hide PVA. hide SA.
  (* the two conservative bounds *)
  do 14 zstep.
  (* zlib 1.4: they saturate: sltu a3,a5,a1 ; sltu a4,a2,a1 ; neg a3 ; neg a4 ; or a4,a4,a2 ; or a5,a3,a5 *)
  zstep. zstep. zstep. zstep. zstep.
  sat_toA (n + Z.shiftr n 3 + (Z.shiftr n 8 + Z.shiftr n 9) + 4).
  zstep. sat_toA (n + 7 + Z.shiftr n 5 + (Z.shiftr n 7 + Z.shiftr n 11)).
  (* beqz a0 (pv) ; auipc ; ld GOT ; ld a6 = SHB ; addi a2,a0,64 ; srl ; add ; lbu shadow(pv + 64) ; bnez ; ld zalloc ; beqz *)
  zstep. brF_f K0. clear K0.
  (* both + 0x5c: and a2,a0,7 ; bnez -> unimp *)
  zstep. zstep. brF_f KTa. clear KTa.
  do 6 zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8.
  zstep. zstep. if_false. zstep. zstep. brF_f K1. clear K1.
  (* zfree *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9.
  zstep. zstep. if_false. zstep. zstep. brF_f K2. clear K2.
  (* state *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7.
  zstep. zstep. if_false. zstep. zstep. brF_f K3. clear K3.
  (* both + 0xc4: and t1,a3,7 ; bnez -> unimp *)
  zstep. zstep. brF_f KTb. clear KTb.
  (* state->strm == strm *)
  zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
  sh_rd SZS 0. zstep. zstep. if_false. zstep. zstep. brF_t K4. clear K4.
  (* status *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep.
  replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false. zstep. rewrite (sx32_small st) by exact STR.
  (* both + 0x330 (ASan + 0x2f0): the selection, from the wrapper length in t0; both: t4 is the loops' (y29) *)
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (SEL : forall (wl : Z) (y6 y7 y10 y13 y28 y29 : word), 0 <= wl < 2 ^ 33 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdRawU.dwrap wrap sst gh ex xl nm nbs cm cbs hc = wl ->
      evtF psegs RNG Q
        (MS (mkR x1 (Z_to_bv 64 (sp + -16)) x3 x4 (Z_to_bv 64 wl) y6 y7 x8 x9 y10 (Z_to_bv 64 n) (Z_to_bv 64 S) y13
                 (Z_to_bv 64 (n + Z.shiftr n 3 + (Z.shiftr n 8 + Z.shiftr n 9) + 4)) (Z_to_bv 64 (n + 7 + Z.shiftr n 5 + (Z.shiftr n 7 + Z.shiftr n 11)))
                 (Z_to_bv 64 (n + 7)) (Z_to_bv 64 2147450880)
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 x30 x31)
            F (Z_to_bv 64 (AddrAU.f_deflateBound_z + 0x330)) fc None M0 (seg_rom psegs)))
  end.
  { intros wl y6 y7 y10 y13 y28 y29 WLR WLE.
    exact (adb_selA RNG F fc sp lo S n Q m m0 wrap sst gh wb hb lvl ex xl nm cm hc nbs cbs junk SVS wl
             x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x30 x31 y6 y7 y10 y13 y28 y29
             LO SP16 SPH SPL LO0 S0 S8 SR SI RIMG RSTK RS RSS MI RT CWB CHB CLV SZS NR WBR HBR LVR K S7 SSS HN744 ESVS MU WM
             SQ3 SQ5 SQ7 SQ8 SQ9 SQ11 SQ12 SQ14 SQ25 ST FR WLR WLE). }
  (* both + 0x140 (ASan + 0x130): deflateStateCheck passed *)
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL : forall y6 y13 : word,
      evtF psegs RNG Q
        (MS (mkR x1 (Z_to_bv 64 (sp + -16)) x3 x4 (Z_to_bv 64 (SVP + 7)) y6 x7 x8 x9 (Z_to_bv 64 st) (Z_to_bv 64 n)
                 (Z_to_bv 64 (pv + 56)) y13
                 (Z_to_bv 64 (n + Z.shiftr n 3 + (Z.shiftr n 8 + Z.shiftr n 9) + 4))
                 (Z_to_bv 64 (n + 7 + Z.shiftr n 5 + (Z.shiftr n 7 + Z.shiftr n 11)))
                 (Z_to_bv 64 (n + 7)) (Z_to_bv 64 2147450880)
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (AddrAU.f_deflateBound_z + 0x140)) fc None M0 (seg_rom psegs)))
  end.
  { intros y6 y13.
    exact (adb_tailA RNG F fc sp lo pv S n Q m m0 za zf st wrap sst gh wb hb lvl ex xl nm cm hc nbs cbs junk SVP SVS
             x1 x3 x4 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 y6 y13
             LO SP16 SPH SPL PV0 PV8 PVM PVA S0 S8 SM SA PS SI PI LI RIMG RSTK RPV RPVS RS RSS MI RT
             ZS SC CWR CGZ CWB CHB CSS CLV SZP SZS ZA ZF NR WRR SSR GHR WBR HBR LVR HDR K PV7 S7 LO0 PVR SR SPS SSS HN14 HN744
             ESVP ESVS STR MU WM SQ3 SQ5 SQ7 SQ8 SQ9 SQ11 SQ12 SQ14 SQ25 ST FR SEL). }
  (* the status: 42 and 666 by two compares, the six others by the bit table *)
  unfold drk_status_ok in SOK. cbn [In] in SOK.
  destruct SOK as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; subst st.
  - zstep. zstep. zstep. brF_t B. clear B. zstep. zstep. brF_t B'. clear B'. apply TAIL.
  - zstep. zstep. zstep. brF_f B. clear B. do 4 zstep. zstep. brF_f B'. clear B'. apply TAIL.
  - zstep. zstep. zstep. brF_f B. clear B. do 4 zstep. zstep. brF_f B'. clear B'. apply TAIL.
  - zstep. zstep. zstep. brF_f B. clear B. do 4 zstep. zstep. brF_f B'. clear B'. apply TAIL.
  - zstep. zstep. zstep. brF_f B. clear B. do 4 zstep. zstep. brF_f B'. clear B'. apply TAIL.
  - zstep. zstep. zstep. brF_f B. clear B. do 4 zstep. zstep. brF_f B'. clear B'. apply TAIL.
  - zstep. zstep. zstep. brF_f B. clear B. do 4 zstep. zstep. brF_f B'. clear B'. apply TAIL.
  - zstep. zstep. zstep. brF_t B. clear B. zstep. zstep. brF_f B'. clear B'. zstep. zstep. brF_f B''. clear B''.
    zstep. apply TAIL.
Qed.
End Walk.
