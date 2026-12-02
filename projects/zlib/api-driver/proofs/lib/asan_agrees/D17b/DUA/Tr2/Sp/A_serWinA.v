(*           (               ; claim                    ,            's hand-off       ,                  ),             the
   WINDOW blocks of the r2 ASan dsl_serialize's two kind tails (          cut,            's                   ), walked by
   symbol + offset on the r2 ASan listing (                           ). After inflateGetDictionary / deflateGetDictionary
   returned rc with the window d in dsl.c's ser_win (dp) and its length in the cell lp: rc /= Z_OK or len > 0x8000 ->
   dsl_ser_u32 (-1); else dsl_ser_u32 (len), then the len bytes by the inline FNV-64 loop under the 4 MiB cap (S + 16 := 1
   at the cap). The model: DslZlib.ser_window (rc, d), appended to S's stream (A_serU32A.scellsA).
   ONE statement, TWO code instances: the two blocks have the same instructions but for two registers and one load
   (KI: the length cell in s8, S + 8's shadow pointer in s9; KD: the length cell in s4, the pointer reloaded into a7 from the
   frame slot SPF + 16), so they are stated as ser_winIA (KI_TAIL, + 0x444 .. the join + 0x514) and ser_winDA (KD_TAIL,
   + 0x6e4 .. + 0x7b8) over the same premises and the same post, with the loop lemmas ser_win_loopIA / ser_win_loopDA
   (heads + 0x4a4 / + 0x748, cap paths + 0x89c / + 0x8bc); the proofs share one script.
   Statements first (   ): to           , copy            , before the walks. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require Import DslBytes.   (* first: its [byte] (= Z) must not shadow BvBase.byte *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr InitMem RunConst Frame SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import H_fold.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require H_serbytes H_seru32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_serBytesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_serU32A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(** the code points (f_dsl_serialize + off) *)
Definition A_WIN_I : Z := (addr! (AddrA.f_dsl_serialize + 0x444)).       (** K_INF: after inflateGetDictionary returned *)
Definition A_WIN_LOOP_I : Z := (addr! (AddrA.f_dsl_serialize + 0x4a4)).  (** K_INF: the window bytes loop's head *)
Definition A_WIN_JOIN_I : Z := (addr! (AddrA.f_dsl_serialize + 0x514)).  (** K_INF: the window's end (KI_TAIL's join) *)
Definition A_WIN_D : Z := (addr! (AddrA.f_dsl_serialize + 0x6e4)).       (** K_DEF: after deflateGetDictionary returned *)
Definition A_WIN_LOOP_D : Z := (addr! (AddrA.f_dsl_serialize + 0x748)).  (** K_DEF: the window bytes loop's head *)
Definition A_WIN_JOIN_D : Z := (addr! (AddrA.f_dsl_serialize + 0x7b8)).  (** K_DEF: the window's end (KD_TAIL's join) *)

(** the facts both blocks take: S and the caller's stack as A_serU32A.ser_u32A takes them, S's stream so far, and what
    GetDictionary handed back (A_igdwStmtGD / ZdStmt2GDA's post): rc, the length cell, the window's bytes in ser_win with
    their zero shadow (dp: a dsl.c static in the image) *)
Definition win_preA (RNG : footprint) (S QS sp lo dp lp rcv : Z) (d : list Z) (jl : word) (s : list Z) (m : mem) : Prop :=
  S mod 8 = 0 /\ HIGHMEM_LO <= S /\ S + 20 <= 2^47 /\ QS = Z.shiftr S 3 + SHB /\ QS + 3 <= S
  /\ sp mod 16 = 0 /\ HIGHMEM_LO <= lo /\ lo + 16 <= sp /\ sp <= 2^47 /\ (S + 20 <= lo \/ sp <= S)
  /\ mem_inv psegs m /\ stk psegs m lo sp /\ shbase_ok psegs m /\ bytes_at psegs m QS (repeat (Z_to_bv 8 0) 3)
  /\ A_serU32A.scellsA m S s
  /\ -2^63 <= rcv < 2^63 /\ zlength d <= 32768 /\ Forall (fun b => 0 <= b < 256) d
  /\ rw_cells psegs m lp [C4 (if rcv =? OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.Z_OK then wz (zlength d) else jl)]
  /\ bytes_at psegs m dp (Stdio.to_bytes d) /\ AddrA.img_lo <= dp /\ dp + zlength d <= AddrA.img_hi
  /\ (0 < zlength d -> shz psegs m dp (zlength d))
  /\ rng RNG S 20 /\ rng RNG QS 3 /\ rng RNG (sp - 16) 16 /\ rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)
  /\ rng RNG lp 4 /\ (0 < zlength d -> rng RNG (Z.shiftr dp 3 + SHB) (Z.of_nat (nshz dp (zlength d)))).

(** lw's sign extension of a small non-negative word *)
Lemma sx32_small : forall x, 0 <= x < 2^31 -> sx32 (Z_to_bv 64 x) = Z_to_bv 64 x.
Proof.
  intros x Hx. unfold sx32. f_equal. rewrite Z_to_bv_unsigned.
  change (bv_modulus 64) with 18446744073709551616.
  rewrite (bv_wrap_small 64 x) by (change (bv_modulus 64) with 18446744073709551616; lia).
  unfold bv_swrap. change (bv_half_modulus 32) with 2147483648.
  rewrite bv_wrap_small by (change (bv_modulus 32) with 4294967296; lia). lia.
Qed.

(* ===================================================================== *)
(** ** The tails' transport helpers (ONE home,                  ,    )    *)
(* ===================================================================== *)
(** KI_TAIL / KD_TAIL carry the GetDictionary buffers' slice facts and the streams' cells across the calls before it
    (inflateMark / deflatePending / deflateBound and dsl_ser_u32): none of those calls writes the shadow band, so a slice
    fact rides through their munch; a cell outside every window rides through by ShadowKitA.rw_cells_munch. *)

(** a slice's facts (A_irwStmt.slice_okIA = ZdStmtA.slice_okA, the same body) over a munch that misses the shadow band *)
Lemma slice_body_munchA : forall (RNG : footprint) (m m' : mem) (W : list (Z * Z)) (A k : Z),
  (forall P n, A <= P -> P + n <= A + k -> 0 < n ->
     shz psegs m P n /\ Callee6a.asan_win m P n /\ rng RNG P n /\ CalleeF6a.win_shad_rng RNG P n) ->
  munch W m m' -> wmono psegs m m' -> (forall x, SHB <= x < HIGHMEM_LO -> outside W x) -> 0 <= A -> A + k <= 2^47 ->
  (forall P n, A <= P -> P + n <= A + k -> 0 < n ->
     shz psegs m' P n /\ Callee6a.asan_win m' P n /\ rng RNG P n /\ CalleeF6a.win_shad_rng RNG P n).
Proof.
  intros RNG m m' W A k H MU WM BAND A0 AH P n H1 H2 H3.
  destruct (H P n H1 H2 H3) as (SZ & (AR & NB & RLO & RHI & R1 & R2 & R3 & R4 & SW) & RR & WR).
  split; [eapply A_u32.shz_munch; [lia| lia| lia| exact BAND| exact SZ| exact MU]|].
  split; [| split; [exact RR| exact WR]].
  split; [exact AR|]. split; [exact NB|]. exists RLO, RHI. repeat (split; [assumption|]).
  unfold ShadowWrA.shw in *. eapply wr_at_transport; [exact SW| exact WM].
Qed.

Lemma slice_okIA_munchA : forall (RNG : footprint) (m m' : mem) (W : list (Z * Z)) (A k : Z),
  A_irwStmt.slice_okIA RNG m A k -> munch W m m' -> wmono psegs m m' ->
  (forall x, SHB <= x < HIGHMEM_LO -> outside W x) -> 0 <= A -> A + k <= 2^47 -> A_irwStmt.slice_okIA RNG m' A k.
Proof. intros RNG m m' W A k H MU WM BAND A0 AH. unfold A_irwStmt.slice_okIA in *. eapply slice_body_munchA; eassumption. Qed.

Lemma slice_okA_munchA : forall (RNG : footprint) (m m' : mem) (W : list (Z * Z)) (A k : Z),
  ZdStmtA.slice_okA RNG m A k -> munch W m m' -> wmono psegs m m' ->
  (forall x, SHB <= x < HIGHMEM_LO -> outside W x) -> 0 <= A -> A + k <= 2^47 -> ZdStmtA.slice_okA RNG m' A k.
Proof. intros RNG m m' W A k H MU WM BAND A0 AH. unfold ZdStmtA.slice_okA in *. eapply slice_body_munchA; eassumption. Qed.

Section SerWinA.
  Context {rc : runConstT}.

  (* a zero shadow byte of S at offset [k] of its shadow [B], read at address [a] (A_serBytesA's srd) *)
  Local Ltac srd H k a :=
    lazymatch type of H with bytes_at ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
      let RD := fresh "RD" in
      pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) a H
                    ltac:(apply nth_error_repeat; lia) ltac:(lia) ltac:(f_equal; lia)) as RD
    end.

  (** K_INF's window loop at + 0x4a4, round [i] of [n] (k = n - i rounds left), c = |acc| bytes taken before: A_serBytesA's
      ser_loopA with the window's registers: a0 = s6 = P + i (the byte, P = dp), a1 = the FNV prime, a2 = c + 1 + i,
      a3 = the cap counter, a4 = QS, s3 = S, s4 = n - i, s5 = S + 8, s7 = SHB, s9 = QS + 1. Leaves for the join + 0x514 *)
  Lemma ser_win_loopIA : forall (k : nat) (Q : machine_state -> Prop) (RNG : footprint) (S QS P n i : Z) (acc : list Z)
      (tr : Z) (bs : list byte) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x24 x26 x27 x28 x29 x30 x31 : word),
    S mod 8 = 0 -> HIGHMEM_LO <= S -> S + 20 <= 2^47 -> QS = Z.shiftr S 3 + SHB -> QS + 3 <= S ->
    0 < P -> P + n <= 2^47 -> (P + n <= S \/ S + 20 <= P) -> Z.of_nat (length bs) = n ->
    0 <= zlength acc <= 4194304 -> 0 <= i < n -> zlength acc + i <= 4194304 -> Z.of_nat k = n - i ->
    shz psegs m P n -> mem_inv psegs m -> bytes_at psegs m P bs -> bytes_at psegs m QS (repeat (Z_to_bv 8 0) 3) ->
    rw_cells psegs m S [C8 (wz (fnv64 (acc ++ firstn (Z.to_nat i) (map bv_unsigned bs))));
                        C8 (wz (zlength acc + i)); C4 (wz tr)] ->
    rng RNG S 20 -> rng RNG QS 3 -> rng RNG P n -> rng RNG (Z.shiftr P 3 + SHB) (Z.of_nat (nshz P n)) ->
    (forall (m' : mem) (y10 y11 y12 y13 y15 y16 y20 y22 : word),
       munch [(S, S + 20)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       A_serBytesA.ser_cellsA m' S acc tr (map bv_unsigned bs) n ->
       evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 y13 (wz QS) y15 y16 x17 x18 (wz S) y20 (wz (S + 8))
                                 y22 (wz SHB) x24 (wz (QS + 1)) x26 x27 x28 x29 x30 x31)
                            F (wz A_WIN_JOIN_I) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (P + i)) (wz 1099511628211) (wz (zlength acc + 1 + i))
                              (wz (zlength acc + i - 4194304)) (wz QS) x15 x16 x17 x18 (wz S) (wz (n - i)) (wz (S + 8))
                              (wz (P + i)) (wz SHB) x24 (wz (QS + 1)) x26 x27 x28 x29 x30 x31)
                         F (wz A_WIN_LOOP_I) fc None m (seg_rom psegs)).
  Proof.
    induction k as [|k IH]; intros until x31;
      intros S8 SH S47 EQS QS3 P0 P47 APART LEN ACL Hi Hc Hk SZP MI PB SZS SC RS RQS RP RPS K; [lia|].
    unfold A_WIN_LOOP_I, A_WIN_JOIN_I in *.
    set (bz := map bv_unsigned bs) in *.
    set (c := zlength acc) in *.
    assert (LBZ : length bz = length bs) by (subst bz; apply length_map).
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    pose proof (H_serbytes.fnv64_range (acc ++ firstn (Z.to_nat i) bz)) as Rh.
    pose proof (munch_refl [(S, S + 20)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside [(S, S + 20)] x).
    { intros x Hx. cbn [outside]. unfold SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    assert (SZPh : id (shz psegs m P n)) by exact SZP. clear SZP.
    assert (SZSh : id (bytes_at psegs m QS (repeat (Z_to_bv 8 0) 3))) by exact SZS. clear SZS.
    pose proof SH as SHu. unfold HIGHMEM_LO in SHu.
    (* beqz a3 (the cap counter) *)
    zstep.
    destruct (Z.eq_dec (c + i) 4194304) as [CAP|ROOM].
    - (* the cap: addi a0,s3,16 ; srli a1,a0,3 ; add a1,a1,s7 ; lb a1 = shadow (S + 16) ; bnez not taken ; li a1,1 ;
         sw a1,0(a0) ; j the join *)
      brF_t K0. clear K0.
      zstep. zstep. zstep.
      rewrite (A_serBytesA.shr_off S 16 2) by lia. rewrite <- EQS.
      pose proof SZSh as SZS0. unfold id in SZS0.
      srd SZS0 2 (wa (QS + 2)).
      zstep. zstep. if_false.
      zstep. zstep. zstep.
      eapply K; [exact MU| exact WM| exact MI|].
      right. exists i. split; [lia|]. split; [exact CAP|]. exact SC.
    - brF_f_by K0 ltac:(change 18446744073709551615 with (Z.ones 64) in K0; rewrite Z.land_ones in K0 by lia;
                        Z.div_mod_to_equations; lia).
      clear K0.
      (* srli a5,a0,3 ; add a5,a5,s7 ; lb a5 = shadow (P + i) ; a whole granule (bnez not taken) or the partial last one
         (bnez taken to + 0x4fc ; andi a6,a0,7 ; blt a6,a5 back to + 0x4b8) *)
      zstep. zstep.
      unfold id in SZPh.
      destruct (shz_read psegs m P n (P + i) ltac:(lia) ltac:(lia) ltac:(lia) SZPh ltac:(lia)) as (ks & RDP & AOK).
      unfold shadow_of in RDP.
      assert (QSin : Z.shiftr P 3 + SHB <= Z.shiftr (P + i) 3 + SHB
                     /\ Z.shiftr (P + i) 3 + SHB + 1 <= Z.shiftr P 3 + SHB + Z.of_nat (nshz P n)).
      { clear - P0 P47 Hi. rewrite A_serBytesA.nshz_valB by lia. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        assert (P / 8 <= (P + i) / 8) by (apply Z.div_le_mono; lia).
        assert ((P + i) / 8 <= (P + n - 1) / 8) by (apply Z.div_le_mono; lia). lia. }
      set (QP := Z.shiftr (P + i) 3 + SHB) in *.
      set (SPB := Z.shiftr P 3 + SHB) in *. set (NPB := Z.of_nat (nshz P n)) in *.
      lazymatch type of RDP with mrd ?s ?mm (wa QP) = _ =>
        assert (RDQ : ov_read_bytes s mm (wa QP) 1 = Some [Z_to_bv 8 ks]) by (rewrite ov_rdn, rdn_unfold, RDP; reflexivity) end.
      zstep.
      destruct (Z.eqb_spec ks 0) as [KZ|KN].
      1: (subst ks; zstep; if_false).
      2: (assert (KR' : 1 <= ks <= 7) by (destruct AOK as [A0|(A1 & A2)]; lia);
          rewrite (sxb_small ks) by lia;
          zstep; brF_t K3; clear K3;
          zstep; zstep;
          rewrite (lts_land7 (P + i) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia)).
      (* lbu a5,0(a4) = shadow (S) ; bnez not taken *)
      all: pose proof SZSh as SZS0; unfold id in SZS0.
      all: srd SZS0 0 (wa QS).
      all: zstep. all: zstep. all: if_false.
      (* lbu a5,0(s6) = the byte ; ld a6,0(s3) ; xor a5,a6,a5 ; mul a5,a5,a1 *)
      all: destruct (nth_error_in bs i ltac:(lia) ltac:(lia)) as (b & NB & ZB).
      all: pose proof (u8ro_read psegs _ P bs i b (wa (P + i)) PB NB ltac:(lia) eq_refl) as RDB.
      all: zstep. all: zstep. all: zstep. all: zstep.
      all: fold (acc ++ firstn (Z.to_nat i) bz).
      all: replace (wz (Z.lxor (fnv64 (acc ++ firstn (Z.to_nat i) bz)) (bv_unsigned b) * 1099511628211))
             with (wz (fnv64 (acc ++ firstn (Z.to_nat (i + 1)) bz)))
             by (rewrite Z.add_1_r, Z2Nat.inj_succ by lia; subst bz;
                 rewrite (firstn_S_snoc _ _ (bv_unsigned b)) by (rewrite nth_error_map, NB; reflexivity);
                 rewrite app_assoc, H_serbytes.fnv64_snoc; unfold fnv_step, m64, ones64, fnv_prime;
                 change 18446744073709551615 with (Z.ones 64);
                 rewrite Z.land_ones, Z_to_bv_mod64', Z.mul_comm by lia; reflexivity).
      (* sd a5,0(s3) : the hash *)
      all: zstep.
      (* lbu a5,0(s9) = shadow (S + 8) ; bnez not taken *)
      all: lazymatch goal with M : munch _ _ ?mf |- _ =>
             assert (SZS1 : bytes_at psegs mf QS (repeat (Z_to_bv 8 0) 3))
               by (unfold id in SZSh; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch;
                   [exact SZSh| exact M| intros j Hj; rewrite repeat_length in Hj; cbn [outside];
                                          repeat split; try exact I; lia]) end.
      all: srd SZS1 1 (wa (QS + 1)).
      all: zstep. all: zstep. all: if_false.
      (* sd a2,0(s5) : the count *)
      all: zstep.
      (* addi a2,a2,1 ; addi s4,s4,-1 ; addi a0,a0,1 ; addi s6,s6,1 ; addi a3,a3,1 ; bnez s4 *)
      all: zstep. all: zstep. all: zstep. all: zstep. all: zstep. all: zstep.
      all: destruct (Z.eq_dec (i + 1) n) as [END|MORE].
      (* the last byte: bnez not taken ; j the join *)
      1,3: brF_f_by Br ltac:(lia); clear Br; zstep;
           eapply K; [exact MU| exact WM| exact MI|];
           left; split; [lia|];
           rewrite firstn_all2 in SC by (rewrite LBZ; lia);
           replace (c + n) with (c + 1 + i) by lia; exact SC.
      (* another byte: bnez taken, the loop head *)
      all: brF_t_by Br ltac:(lia); clear Br.
      all: replace (P + i + 1) with (P + (i + 1)) by lia.
      all: replace (n - i + -1) with (n - (i + 1)) by lia.
      all: replace (c + 1 + i + 1) with (c + 1 + (i + 1)) by lia.
      all: replace (c + i - 4194304 + 1) with (c + (i + 1) - 4194304) by lia.
      all: replace (c + 1 + i) with (c + (i + 1)) in SC by lia.
      all: eapply (IH Q RNG S QS P n (i + 1) acc tr bs); try eassumption; try lia.
      all: lazymatch goal with
           | |- shz _ _ _ _ => eapply A_u32.shz_munch; [lia| lia| lia| exact BAND| exact SZPh| exact MU]
           | |- bytes_at _ _ _ (repeat _ _) =>
               unfold id in SZSh; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch;
               [exact SZSh| exact MU| intros j Hj; rewrite repeat_length in Hj; cbn [outside];
                                      repeat split; try exact I; lia]
           | |- forall _, _ =>
               intros m' y10 y11 y12 y13 y15 y16 y20 y22 MU' WM' MI' SC';
               eapply K; [eapply munch_trans; [exact MU| exact MU']| eapply wmono_trans; [exact WM| exact WM']
                         | exact MI'| exact SC']
           end.
  Qed.

  (** K_INF's window block, + 0x444 .. + 0x514: s3 = S, s5 = S + 8, s6 = dp, s7 = SHB, s8 = lp, s9 = shadow (S + 8);
      a0 = rc. It leaves s4 / s6 and the a / t registers; the window's stream is appended to S *)
  Lemma ser_winIA : forall (Q : machine_state -> Prop) (RNG : footprint) (S QS sp lo dp lp rcv : Z) (d : list Z) (jl : word)
      (s : list Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x26 x27 x28 x29 x30 x31 : word),
    win_preA RNG S QS sp lo dp lp rcv d jl s m ->
    (forall (m' : mem) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y22 y28 : word),
       munch [(sp - 16, sp); (S, S + 20)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       A_serU32A.scellsA m' S (s ++ DslZlib.ser_window (rcv, d)) ->
       evtF psegs RNG Q (MS (mkR y1 (wz sp) x3 x4 y5 y6 y7 x8 x9 y10 y11 y12 y13 y14 y15 y16 y17 x18 (wz S) y20 (wz (S + 8))
                                 y22 (wz SHB) (wz lp) (wz (QS + 1)) x26 x27 y28 x29 x30 x31)
                            F (wz A_WIN_JOIN_I) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz rcv) x11 x12 x13 x14 x15 x16 x17 x18 (wz S) x20 (wz (S + 8))
                              (wz dp) (wz SHB) (wz lp) (wz (QS + 1)) x26 x27 x28 x29 x30 x31)
                         F (wz A_WIN_I) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PRE K.
    destruct PRE as (S8 & SH & S47 & EQS & QS3 & SP16 & LOH & LO & SP47 & APART & MI & ST & SHB0 & SZS & SC
                     & RCR & DL & DB & LPC & DPB & DPL & DPH & DSZ & RS & RQS & RF & RIMG & RLP & RDS).
    unfold A_WIN_I, A_WIN_JOIN_I in *.
    pose proof SH as SHu. unfold HIGHMEM_LO in SHu. pose proof LOH as LOHu. unfold HIGHMEM_LO in LOHu.
    assert (DL0 : 0 <= zlength d) by (unfold zlength; lia).
    (* S's shadow lies in the shadow band, below the stack floor *)
    assert (QSB : SHB <= QS /\ QS + 3 <= HIGHMEM_LO).
    { rewrite EQS. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB, HIGHMEM_LO in *.
      Z.div_mod_to_equations. lia. }
    unfold SHB, HIGHMEM_LO in QSB.
    (* bnez a0 (rc) *)
    zstep.
    destruct (Z.eq_dec rcv 0) as [R0|RN].
    - (* rc = Z_OK: lw s4,0(s8) = len ; lui a0,0x8 ; bltu a0,s4 (not taken: len <= 0x8000) *)
      subst rcv. brF_f Br. clear Br.
      change (0 =? OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.Z_OK) with true in LPC. cbv iota in LPC.
      zstep. rewrite (sx32_small (zlength d)) by lia. zstep. zstep.
      brF_f Br. clear Br.
      (* mv a0,s3 ; mv a1,s4 ; jal dsl_ser_u32 (S, len) *)
      zstep. zstep. zstep.
      eapply (A_serU32A.ser_u32A Q RNG S QS (zlength d) sp lo s); try eassumption; try reflexivity; try lia.
      intros m1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 MU1 WM1 MI1 ST1 SC1.
      lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?a)) _ _ _ _) =>
        replace (ret_pc (Z_to_bv 64 a)) with (Z_to_bv 64 a) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
      (* beqz s4 (len) *)
      zstep.
      destruct (Z.eq_dec (zlength d) 0) as [D0|DP].
      + (* no byte: the join *)
        brF_t Br. clear Br.
        assert (DN : d = []) by (destruct d; [reflexivity| unfold zlength in D0; cbn [length] in D0; lia]). subst d.
        eapply K; [exact MU1| exact WM1| exact MI1| exact ST1|].
        unfold DslZlib.ser_window. cbn [zlength length Z.of_nat Z.eqb Z.leb andb app].
        rewrite app_nil_r. exact SC1.
      + brF_f Br. clear Br.
        (* the S cells after the u32, as the loop's cells over the accepted prefix *)
        set (s1 := s ++ DslState.ser_u32 (zlength d)) in *.
        assert (SZS1 : bytes_at psegs m1 QS (repeat (Z_to_bv 8 0) 3)).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch; [exact SZS| exact MU1|].
          intros j Hj; rewrite repeat_length in Hj; cbn [outside]; unfold SHB in *. repeat split; try exact I; lia. }
        (* lbu a0,0(s9) = shadow (S + 8) ; bnez not taken *)
        srd SZS1 1 (wa (QS + 1)).
        zstep. zstep. if_false.
        (* li a0,1 ; ld a3,0(s5) = c ; lui a4 ; srli a5,s3,3 ; slli a0,a0,40 ; addi a1,a0,435 ; addi a2,a3,1 ;
           add a4,a3,a4 ; srli a3,a3,22 ; sltu a0,zero,a3 ; addi a0,a0,-1 ; and a3,a0,a4 ; add a4,a5,s7 ; mv a0,s6 *)
        unfold A_serU32A.scellsA in SC1.
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        assert (CL : 0 <= zlength (firstn (Z.to_nat 4194304) s1) <= 4194304) by (unfold zlength; rewrite length_firstn; lia).
        (* the count read back by srli carries the 64-bit mask (the window's order of the two uses of a3) *)
        replace (Z.land (zlength (firstn (Z.to_nat 4194304) s1)) 18446744073709551615)
          with (zlength (firstn (Z.to_nat 4194304) s1))
          by (change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).
        rewrite (A_serBytesA.cap_ctr_landA (zlength (firstn (Z.to_nat 4194304) s1))) by lia.
        rewrite <- EQS.
        set (bs := Stdio.to_bytes d) in *.
        assert (LBS : Z.of_nat (length bs) = zlength d) by (subst bs; unfold Stdio.to_bytes, zlength; rewrite length_map; reflexivity).
        assert (BZ : map bv_unsigned bs = d).
        { subst bs. unfold Stdio.to_bytes. rewrite map_map. rewrite <- (map_id d) at 2. apply map_ext_in.
          intros b Hb. rewrite Forall_forall in DB. specialize (DB b Hb). rewrite Z_to_bv_unsigned.
          apply bv_wrap_small. change (bv_modulus 8) with 256. lia. }
        pose proof (ser_win_loopIA (Z.to_nat (zlength d)) Q RNG S QS dp (zlength d) 0 (firstn (Z.to_nat 4194304) s1)
                      (if zlength s1 <=? 4194304 then 0 else 1) bs m1) as L0.
        rewrite !Z.add_0_r, Z.sub_0_r in L0.
        change (firstn (Z.to_nat 0) (map bv_unsigned bs)) with (@nil Z) in L0. rewrite app_nil_r in L0.
        eapply L0; try eassumption; try lia.
        * eapply A_u32.shz_munch; [lia| lia| lia| | exact (DSZ ltac:(lia))| exact MU1].
          intros x Hx. cbn [outside]. unfold SHB, HIGHMEM_LO in *. repeat split; try exact I; lia.
        * eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch; [exact DPB| exact MU1|].
          intros j Hj. unfold Stdio.to_bytes in Hj. rewrite length_map in Hj. cbn [outside].
          unfold zlength in *. repeat split; try exact I; lia.
        * eapply rng_sub; [exact RIMG| lia| lia].
        * exact (RDS ltac:(lia)).
        * intros m2 z10 z11 z12 z13 z15 z16 z20 z22 MU2 WM2 MI2 SC2.
          rewrite BZ in SC2.
          eapply K; [eapply munch_trans; [exact MU1| eapply munch_weaken; [| exact MU2]]
                    | eapply wmono_trans; [exact WM1| exact WM2]| exact MI2| | ].
          -- intros x Hx. cbn [outside] in Hx |- *. tauto.
          -- eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2|].
             cbn [disjoint_from]. split; [lia| exact I].
          -- unfold A_serU32A.scellsA. unfold DslZlib.ser_window.
             replace ((0 =? OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.Z_OK) && (zlength d <=? 32768))%bool with true
               by (symmetry; apply andb_true_iff; split; [reflexivity| apply Z.leb_le; lia]).
             rewrite app_assoc. fold s1.
             (* the cap as an abstract K with its equation by lemma (never computed: 4194304 in unary) *)
             exact (A_serU32A.ser_cells_convA_K (Z.to_nat 4194304) m2 S s1 d (zlength d) (Z2Nat.id 4194304 ltac:(lia))
                      ltac:(unfold zlength in *; lia) ltac:(lia) SC2).
    - (* rc /= Z_OK: bnez taken ; li a1,-1 ; mv a0,s3 ; jal dsl_ser_u32 (S, -1) ; back at the join *)
      brF_t_by Br ltac:(change 18446744073709551615 with (Z.ones 64) in Br; rewrite Z.land_ones in Br by lia;
                        Z.div_mod_to_equations; lia). clear Br.
      zstep. zstep. zstep.
      eapply (A_serU32A.ser_u32A Q RNG S QS (-1) sp lo s); try eassumption; try reflexivity; try lia.
      intros m1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 MU1 WM1 MI1 ST1 SC1.
      lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?a)) _ _ _ _) =>
        replace (ret_pc (Z_to_bv 64 a)) with (Z_to_bv 64 a) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
      eapply K; [exact MU1| exact WM1| exact MI1| exact ST1|].
      unfold DslZlib.ser_window.
      replace ((rcv =? OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.Z_OK) && (zlength d <=? 32768))%bool with false
        by (symmetry; apply andb_false_iff; left; apply Z.eqb_neq; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.Z_OK; lia).
      replace (DslState.ser_u32 4294967295) with (DslState.ser_u32 (-1)) by (vm_compute; reflexivity).
      exact SC1.
  Qed.

  (** K_DEF's window loop at + 0x748: K_INF's with S + 8's shadow pointer in a7 (x17) in place of s9; leaves for + 0x7b8 *)
  Lemma ser_win_loopDA : forall (k : nat) (Q : machine_state -> Prop) (RNG : footprint) (S QS P n i : Z) (acc : list Z)
      (tr : Z) (bs : list byte) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x15 x16 x18 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    S mod 8 = 0 -> HIGHMEM_LO <= S -> S + 20 <= 2^47 -> QS = Z.shiftr S 3 + SHB -> QS + 3 <= S ->
    0 < P -> P + n <= 2^47 -> (P + n <= S \/ S + 20 <= P) -> Z.of_nat (length bs) = n ->
    0 <= zlength acc <= 4194304 -> 0 <= i < n -> zlength acc + i <= 4194304 -> Z.of_nat k = n - i ->
    shz psegs m P n -> mem_inv psegs m -> bytes_at psegs m P bs -> bytes_at psegs m QS (repeat (Z_to_bv 8 0) 3) ->
    rw_cells psegs m S [C8 (wz (fnv64 (acc ++ firstn (Z.to_nat i) (map bv_unsigned bs))));
                        C8 (wz (zlength acc + i)); C4 (wz tr)] ->
    rng RNG S 20 -> rng RNG QS 3 -> rng RNG P n -> rng RNG (Z.shiftr P 3 + SHB) (Z.of_nat (nshz P n)) ->
    (forall (m' : mem) (y10 y11 y12 y13 y15 y16 y20 y22 : word),
       munch [(S, S + 20)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       A_serBytesA.ser_cellsA m' S acc tr (map bv_unsigned bs) n ->
       evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 y11 y12 y13 (wz QS) y15 y16 (wz (QS + 1)) x18 (wz S) y20
                                 (wz (S + 8)) y22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz A_WIN_JOIN_D) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (P + i)) (wz 1099511628211) (wz (zlength acc + 1 + i))
                              (wz (zlength acc + i - 4194304)) (wz QS) x15 x16 (wz (QS + 1)) x18 (wz S) (wz (n - i))
                              (wz (S + 8)) (wz (P + i)) (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A_WIN_LOOP_D) fc None m (seg_rom psegs)).
  Proof.
    induction k as [|k IH]; intros until x31;
      intros S8 SH S47 EQS QS3 P0 P47 APART LEN ACL Hi Hc Hk SZP MI PB SZS SC RS RQS RP RPS K; [lia|].
    unfold A_WIN_LOOP_D, A_WIN_JOIN_D in *.
    set (bz := map bv_unsigned bs) in *.
    set (c := zlength acc) in *.
    assert (LBZ : length bz = length bs) by (subst bz; apply length_map).
    pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
    pose proof (H_serbytes.fnv64_range (acc ++ firstn (Z.to_nat i) bz)) as Rh.
    pose proof (munch_refl [(S, S + 20)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside [(S, S + 20)] x).
    { intros x Hx. cbn [outside]. unfold SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    assert (SZPh : id (shz psegs m P n)) by exact SZP. clear SZP.
    assert (SZSh : id (bytes_at psegs m QS (repeat (Z_to_bv 8 0) 3))) by exact SZS. clear SZS.
    pose proof SH as SHu. unfold HIGHMEM_LO in SHu.
    zstep.
    destruct (Z.eq_dec (c + i) 4194304) as [CAP|ROOM].
    - brF_t K0. clear K0.
      zstep. zstep. zstep.
      rewrite (A_serBytesA.shr_off S 16 2) by lia. rewrite <- EQS.
      pose proof SZSh as SZS0. unfold id in SZS0.
      srd SZS0 2 (wa (QS + 2)).
      zstep. zstep. if_false.
      zstep. zstep. zstep.
      eapply K; [exact MU| exact WM| exact MI|].
      right. exists i. split; [lia|]. split; [exact CAP|]. exact SC.
    - brF_f_by K0 ltac:(change 18446744073709551615 with (Z.ones 64) in K0; rewrite Z.land_ones in K0 by lia;
                        Z.div_mod_to_equations; lia).
      clear K0.
      zstep. zstep.
      unfold id in SZPh.
      destruct (shz_read psegs m P n (P + i) ltac:(lia) ltac:(lia) ltac:(lia) SZPh ltac:(lia)) as (ks & RDP & AOK).
      unfold shadow_of in RDP.
      assert (QSin : Z.shiftr P 3 + SHB <= Z.shiftr (P + i) 3 + SHB
                     /\ Z.shiftr (P + i) 3 + SHB + 1 <= Z.shiftr P 3 + SHB + Z.of_nat (nshz P n)).
      { clear - P0 P47 Hi. rewrite A_serBytesA.nshz_valB by lia. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        assert (P / 8 <= (P + i) / 8) by (apply Z.div_le_mono; lia).
        assert ((P + i) / 8 <= (P + n - 1) / 8) by (apply Z.div_le_mono; lia). lia. }
      set (QP := Z.shiftr (P + i) 3 + SHB) in *.
      set (SPB := Z.shiftr P 3 + SHB) in *. set (NPB := Z.of_nat (nshz P n)) in *.
      lazymatch type of RDP with mrd ?s ?mm (wa QP) = _ =>
        assert (RDQ : ov_read_bytes s mm (wa QP) 1 = Some [Z_to_bv 8 ks]) by (rewrite ov_rdn, rdn_unfold, RDP; reflexivity) end.
      zstep.
      destruct (Z.eqb_spec ks 0) as [KZ|KN].
      1: (subst ks; zstep; if_false).
      2: (assert (KR' : 1 <= ks <= 7) by (destruct AOK as [A0|(A1 & A2)]; lia);
          rewrite (sxb_small ks) by lia;
          zstep; brF_t K3; clear K3;
          zstep; zstep;
          rewrite (lts_land7 (P + i) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia)).
      all: pose proof SZSh as SZS0; unfold id in SZS0.
      all: srd SZS0 0 (wa QS).
      all: zstep. all: zstep. all: if_false.
      all: destruct (nth_error_in bs i ltac:(lia) ltac:(lia)) as (b & NB & ZB).
      all: pose proof (u8ro_read psegs _ P bs i b (wa (P + i)) PB NB ltac:(lia) eq_refl) as RDB.
      all: zstep. all: zstep. all: zstep. all: zstep.
      all: fold (acc ++ firstn (Z.to_nat i) bz).
      all: replace (wz (Z.lxor (fnv64 (acc ++ firstn (Z.to_nat i) bz)) (bv_unsigned b) * 1099511628211))
             with (wz (fnv64 (acc ++ firstn (Z.to_nat (i + 1)) bz)))
             by (rewrite Z.add_1_r, Z2Nat.inj_succ by lia; subst bz;
                 rewrite (firstn_S_snoc _ _ (bv_unsigned b)) by (rewrite nth_error_map, NB; reflexivity);
                 rewrite app_assoc, H_serbytes.fnv64_snoc; unfold fnv_step, m64, ones64, fnv_prime;
                 change 18446744073709551615 with (Z.ones 64);
                 rewrite Z.land_ones, Z_to_bv_mod64', Z.mul_comm by lia; reflexivity).
      all: zstep.
      all: lazymatch goal with M : munch _ _ ?mf |- _ =>
             assert (SZS1 : bytes_at psegs mf QS (repeat (Z_to_bv 8 0) 3))
               by (unfold id in SZSh; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch;
                   [exact SZSh| exact M| intros j Hj; rewrite repeat_length in Hj; cbn [outside];
                                          repeat split; try exact I; lia]) end.
      all: srd SZS1 1 (wa (QS + 1)).
      all: zstep. all: zstep. all: if_false.
      all: zstep.
      all: zstep. all: zstep. all: zstep. all: zstep. all: zstep. all: zstep.
      all: destruct (Z.eq_dec (i + 1) n) as [END|MORE].
      1,3: brF_f_by Br ltac:(lia); clear Br; zstep;
           eapply K; [exact MU| exact WM| exact MI|];
           left; split; [lia|];
           rewrite firstn_all2 in SC by (rewrite LBZ; lia);
           replace (c + n) with (c + 1 + i) by lia; exact SC.
      all: brF_t_by Br ltac:(lia); clear Br.
      all: replace (P + i + 1) with (P + (i + 1)) by lia.
      all: replace (n - i + -1) with (n - (i + 1)) by lia.
      all: replace (c + 1 + i + 1) with (c + 1 + (i + 1)) by lia.
      all: replace (c + i - 4194304 + 1) with (c + (i + 1) - 4194304) by lia.
      all: replace (c + 1 + i) with (c + (i + 1)) in SC by lia.
      all: eapply (IH Q RNG S QS P n (i + 1) acc tr bs); try eassumption; try lia.
      all: lazymatch goal with
           | |- shz _ _ _ _ => eapply A_u32.shz_munch; [lia| lia| lia| exact BAND| exact SZPh| exact MU]
           | |- bytes_at _ _ _ (repeat _ _) =>
               unfold id in SZSh; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch;
               [exact SZSh| exact MU| intros j Hj; rewrite repeat_length in Hj; cbn [outside];
                                      repeat split; try exact I; lia]
           | |- forall _, _ =>
               intros m' y10 y11 y12 y13 y15 y16 y20 y22 MU' WM' MI' SC';
               eapply K; [eapply munch_trans; [exact MU| exact MU']| eapply wmono_trans; [exact WM| exact WM']
                         | exact MI'| exact SC']
           end.
  Qed.

  (** K_DEF's window block, + 0x6e4 .. + 0x7b8: as K_INF's, with the length cell in s4 and S + 8's shadow pointer reloaded
      into a7 from the frame slot SPF + 16 (s1 = SPF), which the u32 call's 16-byte frame below sp does not touch *)
  Lemma ser_winDA : forall (Q : machine_state -> Prop) (RNG : footprint) (S QS sp lo dp lp rcv SPF : Z) (d : list Z) (jl : word)
      (s : list Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    win_preA RNG S QS sp lo dp lp rcv d jl s m ->
    sp <= SPF + 16 -> SPF + 24 <= 2^47 -> (SPF + 24 <= S \/ S + 20 <= SPF + 16) ->
    rw_cells psegs m (SPF + 16) [C8 (wz (QS + 1))] -> rng RNG (SPF + 16) 8 ->
    (forall (m' : mem) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y22 y28 : word),
       munch [(sp - 16, sp); (S, S + 20)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       A_serU32A.scellsA m' S (s ++ DslZlib.ser_window (rcv, d)) ->
       rw_cells psegs m' (SPF + 16) [C8 (wz (QS + 1))] ->
       evtF psegs RNG Q (MS (mkR y1 (wz sp) x3 x4 y5 y6 y7 x8 (wz SPF) y10 y11 y12 y13 y14 y15 y16 y17 x18 (wz S) y20 (wz (S + 8))
                                 y22 (wz SHB) x24 x25 x26 x27 y28 x29 x30 x31)
                            F (wz A_WIN_JOIN_D) fc None m' (seg_rom psegs))) ->
    evtF psegs RNG Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 (wz SPF) (wz rcv) x11 x12 x13 x14 x15 x16 x17 x18 (wz S) (wz lp)
                              (wz (S + 8)) (wz dp) (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz A_WIN_D) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros PRE SPS SP24 SLA SLOT RSL K.
    destruct PRE as (S8 & SH & S47 & EQS & QS3 & SP16 & LOH & LO & SP47 & APART & MI & ST & SHB0 & SZS & SC
                     & RCR & DL & DB & LPC & DPB & DPL & DPH & DSZ & RS & RQS & RF & RIMG & RLP & RDS).
    unfold A_WIN_D, A_WIN_JOIN_D in *.
    pose proof SH as SHu. unfold HIGHMEM_LO in SHu. pose proof LOH as LOHu. unfold HIGHMEM_LO in LOHu.
    assert (DL0 : 0 <= zlength d) by (unfold zlength; lia).
    assert (QSB : SHB <= QS /\ QS + 3 <= HIGHMEM_LO).
    { rewrite EQS. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB, HIGHMEM_LO in *.
      Z.div_mod_to_equations. lia. }
    unfold SHB, HIGHMEM_LO in QSB.
    (* the frame slot rides through a munch over the u32 frame below sp and S *)
    assert (SLOTW : forall W mm mm', munch W mm mm' -> rw_cells psegs mm (SPF + 16) [C8 (wz (QS + 1))] ->
                    (forall x, SPF + 16 <= x < SPF + 24 -> outside W x) -> rw_cells psegs mm' (SPF + 16) [C8 (wz (QS + 1))]).
    { intros W mm mm' M C O. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.rw_cells_munch; [exact C| exact M|].
      intros x Hx. apply O. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. lia. }
    (* bnez a0 (rc) *)
    zstep.
    destruct (Z.eq_dec rcv 0) as [R0|RN].
    - subst rcv. brF_f Br. clear Br.
      change (0 =? OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.Z_OK) with true in LPC. cbv iota in LPC.
      (* lw s4,0(s4) = len ; lui a0,0x8 ; bltu a0,s4 (not taken) *)
      zstep. rewrite (sx32_small (zlength d)) by lia. zstep. zstep.
      brF_f Br. clear Br.
      (* mv a0,s3 ; mv a1,s4 ; jal dsl_ser_u32 (S, len) *)
      zstep. zstep. zstep.
      eapply (A_serU32A.ser_u32A Q RNG S QS (zlength d) sp lo s); try eassumption; try reflexivity; try lia.
      intros m1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 MU1 WM1 MI1 ST1 SC1.
      lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?a)) _ _ _ _) =>
        replace (ret_pc (Z_to_bv 64 a)) with (Z_to_bv 64 a) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
      assert (SLOT1 : rw_cells psegs m1 (SPF + 16) [C8 (wz (QS + 1))])
        by (apply (SLOTW _ m m1 MU1 SLOT); intros x Hx; cbn [outside]; repeat split; try exact I; lia).
      (* ld a7,16(s1) : S + 8's shadow pointer back from the frame slot ; beqz s4 *)
      zstep. zstep.
      destruct (Z.eq_dec (zlength d) 0) as [D0|DP].
      + brF_t Br. clear Br.
        assert (DN : d = []) by (destruct d; [reflexivity| unfold zlength in D0; cbn [length] in D0; lia]). subst d.
        eapply K; [exact MU1| exact WM1| exact MI1| exact ST1| | exact SLOT1].
        unfold DslZlib.ser_window. cbn [zlength length Z.of_nat Z.eqb Z.leb andb app].
        rewrite app_nil_r. exact SC1.
      + brF_f Br. clear Br.
        set (s1 := s ++ DslState.ser_u32 (zlength d)) in *.
        assert (SZS1 : bytes_at psegs m1 QS (repeat (Z_to_bv 8 0) 3)).
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch; [exact SZS| exact MU1|].
          intros j Hj; rewrite repeat_length in Hj; cbn [outside]. repeat split; try exact I; lia. }
        (* lbu a0,0(a7) = shadow (S + 8) ; bnez not taken *)
        srd SZS1 1 (wa (QS + 1)).
        zstep. zstep. if_false.
        unfold A_serU32A.scellsA in SC1.
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        assert (CL : 0 <= zlength (firstn (Z.to_nat 4194304) s1) <= 4194304) by (unfold zlength; rewrite length_firstn; lia).
        replace (Z.land (zlength (firstn (Z.to_nat 4194304) s1)) 18446744073709551615)
          with (zlength (firstn (Z.to_nat 4194304) s1))
          by (change 18446744073709551615 with (Z.ones 64); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).
        rewrite (A_serBytesA.cap_ctr_landA (zlength (firstn (Z.to_nat 4194304) s1))) by lia.
        rewrite <- EQS.
        set (bs := Stdio.to_bytes d) in *.
        assert (LBS : Z.of_nat (length bs) = zlength d) by (subst bs; unfold Stdio.to_bytes, zlength; rewrite length_map; reflexivity).
        assert (BZ : map bv_unsigned bs = d).
        { subst bs. unfold Stdio.to_bytes. rewrite map_map. rewrite <- (map_id d) at 2. apply map_ext_in.
          intros b Hb. rewrite Forall_forall in DB. specialize (DB b Hb). rewrite Z_to_bv_unsigned.
          apply bv_wrap_small. change (bv_modulus 8) with 256. lia. }
        pose proof (ser_win_loopDA (Z.to_nat (zlength d)) Q RNG S QS dp (zlength d) 0 (firstn (Z.to_nat 4194304) s1)
                      (if zlength s1 <=? 4194304 then 0 else 1) bs m1) as L0.
        rewrite !Z.add_0_r, Z.sub_0_r in L0.
        change (firstn (Z.to_nat 0) (map bv_unsigned bs)) with (@nil Z) in L0. rewrite app_nil_r in L0.
        eapply L0; try eassumption; try lia.
        * eapply A_u32.shz_munch; [lia| lia| lia| | exact (DSZ ltac:(lia))| exact MU1].
          intros x Hx. cbn [outside]. unfold SHB, HIGHMEM_LO in *. repeat split; try exact I; lia.
        * eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.bytes_at_munch; [exact DPB| exact MU1|].
          intros j Hj. unfold Stdio.to_bytes in Hj. rewrite length_map in Hj. cbn [outside].
          unfold zlength in *. repeat split; try exact I; lia.
        * eapply rng_sub; [exact RIMG| lia| lia].
        * exact (RDS ltac:(lia)).
        * intros m2 z10 z11 z12 z13 z15 z16 z20 z22 MU2 WM2 MI2 SC2.
          rewrite BZ in SC2.
          eapply K; [eapply munch_trans; [exact MU1| eapply munch_weaken; [| exact MU2]]
                    | eapply wmono_trans; [exact WM1| exact WM2]| exact MI2| | | ].
          -- intros x Hx. cbn [outside] in Hx |- *. tauto.
          -- eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2|].
             cbn [disjoint_from]. split; [lia| exact I].
          -- unfold A_serU32A.scellsA. unfold DslZlib.ser_window.
             replace ((0 =? OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.Z_OK) && (zlength d <=? 32768))%bool with true
               by (symmetry; apply andb_true_iff; split; [reflexivity| apply Z.leb_le; lia]).
             rewrite app_assoc. fold s1.
             exact (A_serU32A.ser_cells_convA_K (Z.to_nat 4194304) m2 S s1 d (zlength d) (Z2Nat.id 4194304 ltac:(lia))
                      ltac:(unfold zlength in *; lia) ltac:(lia) SC2).
          -- apply (SLOTW _ m1 m2 MU2 SLOT1). intros x Hx. cbn [outside]. repeat split; try exact I; lia.
    - (* rc /= Z_OK: bnez taken to + 0x7ac ; li a1,-1 ; mv a0,s3 ; jal dsl_ser_u32 (S, -1) ; back at the join *)
      brF_t_by Br ltac:(change 18446744073709551615 with (Z.ones 64) in Br; rewrite Z.land_ones in Br by lia;
                        Z.div_mod_to_equations; lia). clear Br.
      zstep. zstep. zstep.
      eapply (A_serU32A.ser_u32A Q RNG S QS (-1) sp lo s); try eassumption; try reflexivity; try lia.
      intros m1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 MU1 WM1 MI1 ST1 SC1.
      lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?a)) _ _ _ _) =>
        replace (ret_pc (Z_to_bv 64 a)) with (Z_to_bv 64 a) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
      eapply K; [exact MU1| exact WM1| exact MI1| exact ST1| |].
      + unfold DslZlib.ser_window.
        replace ((rcv =? OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.Z_OK) && (zlength d <=? 32768))%bool with false
          by (symmetry; apply andb_false_iff; left; apply Z.eqb_neq; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.ZIface.Z_OK; lia).
        replace (DslState.ser_u32 4294967295) with (DslState.ser_u32 (-1)) by (vm_compute; reflexivity).
        exact SC1.
      + apply (SLOTW _ m m1 MU1 SLOT). intros x Hx. cbn [outside]. repeat split; try exact I; lia.
  Qed.
End SerWinA.
