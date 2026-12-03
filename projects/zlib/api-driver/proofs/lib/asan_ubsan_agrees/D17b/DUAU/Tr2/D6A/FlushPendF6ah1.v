(* reloc14 bbcb1dabf5b1669039e41db0b62f2993 *)
(*                    (ASan deflate side, footprint form;                  /       ): FlushPend6a.call_fpA replayed
   through E1/SymEx2F's symexF: flush_pending on the dsl ASan image over the ASan kit (DeflKit6a's DI with
   DeflKitA6a's AF6a) and the kit's footprint DeflKitF6a.DKF, calling _tr_flush_bits and __asan_memcpy through
   DeflKitF6a.call_bits6aF / call_amc6aF. The ASan code (AddrAU.f_flush_pending, 504 bytes) saves ra and s0 - s10 in a
   96-byte frame, keeps the shadow base in s6, checks every state / z_stream access against the shadow (14 checks;
   each byte is 0 over AF6a's shz0 facts, so no report is reached), and copies with __asan_memcpy. Each access of a
   run is placed in one of DKF's facts by symexF_acc_hook0 below.
   zlib 1.4 (mmap-port           , the driver's 1.4 ASan image, flush_pending, 488 bytes): the frame is still
   96 bytes but saves ra and s0 - s9 only (no s10: flush_pending+0x4 .. +0x2c); strm is kept in s4 (`mv s4,a0` flush_pending+0x3c), the
   length in s3 (`ld s3,0(s1)` +0x84, `bltu s3,a0` +0x90, `mv s3,a0` +0x94), S + 32 in s5 (`add s5,s0,32`
   +0xb0); the length test is now pending < avail_out (taken) on a zero-extended avail_out (`lwu` +0x8c). The
   pieces' pcs (+0x60, +0xd4, +0x15c), the reads and the store order are as before.
   BOTH image (            , the second both pilot,           ; not of record): flush_pending, 608 bytes. The
   frame is 112 bytes and saves ra and s0 - s11 (SP - 8 .. SP - 104); strm in s2, the shadow base in s7, the length in
   s4, S + 32 in s5, strm + 24 in s6 with its shadow in s11, the other shadows in s8 / s9 / s10. UBSan adds a null and an
   alignment check on strm (+0x38 / +0x44) and on strm->state (+0x74 / +0x7c), and around each of the two pointer bumps
   (next_out, pending_out) the overflow checks `bltu sum,base` / `beqz base` / `beqz sum` with a shadow check of the
   store; all go to the one trap at +0x1e8 and none is taken. The pieces' pcs: +0x74, +0xf4, +0x1ac. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require L1SymSplitE1.    
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.    
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Lemma cell_low4a : forall segs m a v, cell segs m a 8 v -> 0 <= a -> a + 8 <= 2 ^ 64 -> cell segs m a 4 v.
Proof using .    
  intros segs m a v H Ha Ha8. unfold cell in *.
  pose proof (rdn_firstn segs m 8 (zw a) _ 4 H ltac:(lia)) as H4. exact H4.
Qed.

(* the symex configuration: the runs stop at the two calls, their returns and the epilogue *)
Definition fpCA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36%nat]
      [(addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending + 0x74)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending + 0xf4)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending + 0x1ac));
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_bits; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f___asan_memcpy] [].

(* the shadow base the code keeps in s6 *)
Definition SHBV : Z := 2147450880.

(** pointwise facts about wbytes: the composition reorders flush_pending's tail stores into fp_finish's order *)
Lemma wbytes_local : forall bs (m m' : word -> option byte) (a x : word),
  m x = m' x -> wbytes m a bs x = wbytes m' a bs x.
Proof using .    
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.

Lemma wbytes_in_ext : forall bs (m m' : word -> option byte) (a : Z) (x : word),
  0 <= a -> a + Z.of_nat (length bs) <= 2 ^ 64 -> a <= bv_unsigned x < a + Z.of_nat (length bs) ->
  wbytes m (zw a) bs x = wbytes m' (zw a) bs x.
Proof using .    
  induction bs as [|b bs IH]; intros m m' a x H0 H1 Hx; cbn [length Z.of_nat] in *; [lia|].
  rewrite Nat2Z.inj_succ in *. cbn [wbytes].
  replace (zw a + 1)%bv with (zw (a + 1)) by (unfold zw; symmetry; apply Mem.wa_succ).
  destruct (Z.eq_dec (bv_unsigned x) a) as [E|E].
  - rewrite (wbytes_inside _ (a + 1) bs x) by lia. rewrite (wbytes_inside _ (a + 1) bs x) by lia.
    cbv beta. assert (Ex : x = zw a) by (apply bv_eq; rewrite u_zw_small by lia; exact E). subst x.
    unfold bv_eqb. rewrite Z.eqb_refl. reflexivity.
  - apply IH; lia.
Qed.

Lemma wbytes_comm_pt : forall (m : word -> option byte) (a b : Z) (A B : list byte) (x : word),
  0 <= a -> a + Z.of_nat (length A) <= 2 ^ 64 -> 0 <= b -> b + Z.of_nat (length B) <= 2 ^ 64 ->
  (a + Z.of_nat (length A) <= b \/ b + Z.of_nat (length B) <= a) ->
  wbytes (wbytes m (zw a) A) (zw b) B x = wbytes (wbytes m (zw b) B) (zw a) A x.
Proof using .    
  intros m a b A B x Ha0 Ha1 Hb0 Hb1 Hd.
  destruct (Z_lt_dec (bv_unsigned x) b) as [L1|L1];
    [|destruct (Z_lt_dec (bv_unsigned x) (b + Z.of_nat (length B))) as [L2|L2]].
  - rewrite (wbytes_inside (wbytes m (zw a) A) b B x) by lia.
    destruct (Z_lt_dec (bv_unsigned x) a) as [K1|K1];
      [|destruct (Z_lt_dec (bv_unsigned x) (a + Z.of_nat (length A))) as [K2|K2]].
    + rewrite !(wbytes_inside _ a A x) by lia. rewrite (wbytes_inside m b B x) by lia. reflexivity.
    + rewrite (wbytes_in_ext A m (wbytes m (zw b) B) a x) by lia. reflexivity.
    + rewrite !(wbytes_inside _ a A x) by lia. rewrite (wbytes_inside m b B x) by lia. reflexivity.
  - rewrite (wbytes_in_ext B (wbytes m (zw a) A) m b x) by lia.
    rewrite (wbytes_inside (wbytes m (zw b) B) a A x) by lia. reflexivity.
  - rewrite (wbytes_inside (wbytes m (zw a) A) b B x) by lia.
    destruct (Z_lt_dec (bv_unsigned x) a) as [K1|K1];
      [|destruct (Z_lt_dec (bv_unsigned x) (a + Z.of_nat (length A))) as [K2|K2]].
    + rewrite !(wbytes_inside _ a A x) by lia. rewrite (wbytes_inside m b B x) by lia. reflexivity.
    + rewrite (wbytes_in_ext A m (wbytes m (zw b) B) a x) by lia. reflexivity.
    + rewrite !(wbytes_inside _ a A x) by lia. rewrite (wbytes_inside m b B x) by lia. reflexivity.
Qed.

(* three disjoint stores, the first and the last swapped *)
Lemma wbytes_perm3 : forall (Y : word -> option byte) (a b c : Z) (A B C : list byte) (x : word),
  0 <= a -> a + Z.of_nat (length A) <= 2 ^ 64 -> 0 <= b -> b + Z.of_nat (length B) <= 2 ^ 64 ->
  0 <= c -> c + Z.of_nat (length C) <= 2 ^ 64 ->
  (a + Z.of_nat (length A) <= b \/ b + Z.of_nat (length B) <= a) ->
  (a + Z.of_nat (length A) <= c \/ c + Z.of_nat (length C) <= a) ->
  (b + Z.of_nat (length B) <= c \/ c + Z.of_nat (length C) <= b) ->
  wbytes (wbytes (wbytes Y (zw a) A) (zw b) B) (zw c) C x = wbytes (wbytes (wbytes Y (zw c) C) (zw b) B) (zw a) A x.
Proof using .    
  intros Y a b c A B C x Ha0 Ha1 Hb0 Hb1 Hc0 Hc1 Dab Dac Dbc.
  rewrite (wbytes_comm_pt (wbytes Y (zw a) A) b c B C x) by lia.
  rewrite (wbytes_local B (wbytes (wbytes Y (zw a) A) (zw c) C) (wbytes (wbytes Y (zw c) C) (zw a) A) (zw b) x)
    by (apply wbytes_comm_pt; lia).
  apply wbytes_comm_pt; lia.
Qed.

Lemma agree_out_wbytes2 : forall F (m m' : word -> option byte) (a : word) bs,
  agree_out F m m' -> agree_out F (wbytes m a bs) (wbytes m' a bs).
Proof using . intros F m m' a bs H x Hx. apply wbytes_local. exact (H x Hx). Qed.

Lemma grows_wbytes2 : forall bs (m m' : word -> option byte) (a : word),
  (forall x, m x <> None -> m' x <> None) -> forall x, wbytes m a bs x <> None -> wbytes m' a bs x <> None.
Proof using .    
  induction bs as [|b bs IH]; intros m m' a H; cbn [wbytes]; [exact H|].
  apply IH. intros x. cbv beta. destruct (bv_eqb x a); [intros _; discriminate | apply H].
Qed.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp K FR : Z)
          (RNG : footprint).
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation OUTB := (zp_out zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation lbs := (ds_lit_bufsize ds).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - FR).
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K FR.
(* the frame (both 112, flush_pending+0x0 add sp,sp,-112; ASan 96) and __asan_memcpy's window (4096) below it fit in the
   free window *)
Hypothesis HK96 : FR + 112 + 4096 <= K.   (* both: the 112-byte frame (the name kept for the citers' order) *)
Hypothesis TFBITS : tr_flush_bits_run6aF.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Hypothesis HF : DKF RNG K S sp p zp ds.
(* both (             pilot 2): ONE NEW premise the ASan walk never needed: the pointer-overflow check of
   next_out + len (`bltu sum,base; beqz base; beqz sum` -> unimp) asks a non-null next_out, a fact of the callers
   (deflate() returns Z_STREAM_ERROR on next_out == Z_NULL before any flush). UBSan's null and alignment checks of
   strm and strm->state, and the same check's base pending_buf, are the kit's UBT facts (HUB below) *)
Hypothesis HAL : 0 < OUTB.
Let HH : DKH ROM mem S p zp ds flush ra sp K FR := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Let HUB : 0 < S /\ S mod 8 = 0 /\ 0 < strm /\ strm mod 8 = 0 /\ 0 < PB.
Proof.
  pose proof (UBT_d _ _ _ _ _ _ _ _ _ _ _ HH) as U.
  exact (conj (ubt_S1 _ _ U) (conj (ubt_S8 _ _ U) (conj (ubt_strm1 _ _ U) (conj (ubt_strm8 _ _ U) (ubt_pb1 _ _ U))))).
Qed.
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (AF6a S p zp ds sp K FR).

Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

(* DKF's facts as this walk's accesses meet them: the frame below SP, the state's and the z_stream's fields and their
   shadow bytes (in symex's form), and the image (the shadow-base cells) *)
Lemma FRf : rng RNG (sp - K) K.
Proof using HF. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo).
Proof using HF. exact (proj1 (dkf_open _ _ _ _ _ _ _ HF)). Qed.
Lemma FRs : rng RNG S 5968.
Proof using HF. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & H & _). exact H. Qed.
Lemma FRz : rng RNG strm 112.
Proof using HF. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRsd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof using HF HUB.    
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _). unfold ds6_SIZE in HS.
  exact (wsr_divK RNG S 5968 ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRzd : rng RNG (strm / 2 ^ 3 + 2147450880) ((strm + 112 - 1) / 2 ^ 3 - strm / 2 ^ 3 + 1).
Proof using HF HUB.    
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & _ & Hz & _). unfold zsl_SIZE in Hz.
  exact (wsr_divK RNG strm 112 ltac:(lia) ltac:(lia) H).
Qed.

Local Ltac is_arithZ T :=
  lazymatch T with
  | ?A /\ ?B => is_arithZ A; is_arithZ B
  | @eq Z _ _ => idtac
  | ?A \/ ?B => is_arithZ A; is_arithZ B
  | ~ ?A => is_arithZ A
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arith := LiaFastL.prune_arith_ctx.
Local Ltac div_lia0 :=
  first [ (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           keep_arith; Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           Z.div_mod_to_equations; lia) ].
Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_strm p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRzd); [reflexivity | lia | div_lia0]
      | _ => eapply (rng_acc_litZ _ _ _ _ _ _ FRsd); [reflexivity | lia | div_lia0]
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [p_strm p] => acc_by FRz
      | context [S] => acc_by FRs
      | _ => acc_by FRi
      end
  end.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, zsl_SIZE in H.

Local Ltac side_closer :=
  try solve [ assumption
            | lazymatch goal with |- ex _ => fail | |- context [_ / 2 ^ 3] => div_lia0 end
            | first [ lia
                    | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia ]
            | change (2 ^ 3) with 8 in *; zcond_close
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | match goal with H : getr ?rs ?r = ?w |- getr ?rs ?r = ?w => exact H end
            | symex_read_auto
            | sh_rd
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia]
            | change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia
            | symexF_acc ].

Definition fVBA : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6); (35%nat, 2 ^ 63)].

Local Definition fp_hid (P : Prop) : Prop := P.
Local Ltac fp_hide :=
  repeat match goal with
         | H : ?P |- _ =>
             lazymatch P with
             | fp_hid _ => fail
             | context [_ \/ _] => change (fp_hid P) in H
             end
         end.
Local Ltac fp_unhide := unfold fp_hid in *.
Local Ltac run_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (fVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    fp_hide; symexF s6a_segs fpCA fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  try fp_unhide;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac symexF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    let accs := eval vm_compute in (run_accs segs C fuel true dirs rds ss0) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hacc := fresh "Hacc" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | assert (Hacc : accs_ok RNG EE accs);
                [ idtac
                | let Haccs := fresh "Haccs" in
                  assert (Haccs : run_accs segs C fuel true dirs rds (entry_state pcz pins vbx (length pvals) sok)
                                  = accs) by (vm_compute; reflexivity);
                  destruct (symexF_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                            ss1 scs RNG
                            ltac:(vm_compute; reflexivity)
                            ltac:(reflexivity)
                            ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                            Hsc Hpins Hvb Hfb Hsok
                            ltac:(rewrite Haccs; exact Hacc))
                  as (R & HR & Hfr & Hinv & Hms);
                clear Hsc Hpins Hvb Hfb Hsok Hacc Haccs;
                let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
                change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
                cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
                symex_cbn_in Hms; symex_pc_lit_in Hms
              ] ] ] ] ] ]
    end
  end.
Local Ltac obF_acc :=
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac obF_acc_cut :=
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.
Local Ltac scm :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_open_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (fVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs fpCA fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.

(* the facts a run reads, from DI and AF6a on the run's memory *)
Local Ltac open_dia HDI HAF :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let Har := fresh "Har" in let MS := fresh "MS" in let MP := fresh "MP" in let Hpb := fresh "Hpb" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & Hpb & _ & MS & MP & _); unfold mapped, ds6_SIZE, dsl_SIZE in MS, MP;
  unfold dsl_pendA in Hpb;
  let Cw := fresh "Cw" in let Cp := fresh "Cp" in let Ch := fresh "Ch" in let Zs := fresh "Zs" in
  let HRC := fresh "HRC" in let MF := fresh "MF" in let HC := fresh "HC" in
  pose proof HRZ as (Cw & Cp & Ch & Zs & _ & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped in MF;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol);
  let RF := fresh "RF" in
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  let HKF := fresh "HKF" in pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGRm := fresh "HGRm" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGRm) & _);
  let T := fresh "T" in let MZm := fresh "MZm" in
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGRm x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  let HHI := fresh "HHI" in pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO in HHI;
  let AM := fresh "AM" in pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as AM;
  let A0 := fresh "AS0" in let A1 := fresh "AS1" in let A5 := fresh "AS5" in let A6 := fresh "AS6" in
  destruct AM as (A0 & A1 & _ & _ & _ & A5 & A6 & _); unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE, zsl_SIZE in A0, A1, A5, A6;
  let SB := fresh "SB" in let SSS := fresh "SSS" in let SPB := fresh "SPB" in let SST := fresh "SST" in
  let SSK := fresh "SSK" in
  pose proof (proj1 (proj1 HAF)) as SB; pose proof HAF as (_ & SSS & _ & _ & _ & SPB & SST & _ & SSK & _);
  unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  let G1 := fresh "G1" in let G2 := fresh "G2" in
  destruct (shbase_cells s6a_segs _ SB) as (G1 & G2); unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2;
  let G1' := fresh "G1'" in let G2' := fresh "G2'" in
  assert (G1' : rdn s6a_segs _ (zw (0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.a___asan_memcpy_2)) 8 = Some (Z_to_le_bytes 8 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___asan_shadow_memory_dynamic_address)) by exact G1;
  assert (G2' : rdn s6a_segs _ (zw (0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d___asan_shadow_memory_dynamic_address)) 8 = Some (Z_to_le_bytes 8 2147450880)) by exact G2.

(* the stores of a run: DI and AF6a across each, frame stores inside the free window *)
Local Ltac dia_frames HDI HAF X M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      dia_frames HDI HAF X M1;
      lazymatch goal with
      | H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?m1 M1 X, H1' : AF6a _ _ _ _ _ _ _ M1 |- _ =>
          let H2 := fresh "HDI" in let H2' := fresh "HAF" in
          pose proof (DI_st_frame ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; lia)) as H2;
          pose proof (AF_wbytes _ _ _ _ _ _ _ _ _ _ _ HA (ds_strm X) M1 a bs H1' ltac:(lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; intros x Hx; unfold DeflKit6a.GDo; cbn [in_franges]; left; lia)
                        ltac:(lia)) as H2';
          clear H1 H1'
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.

Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

Local Ltac ex2 := lazymatch goal with H : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.
Local Ltac the_DI := lazymatch goal with H : DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac the_AF := lazymatch goal with H : AF6a _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac zs_cell Zs lem C := pose proof (lem s6a_segs _ _ _ _ _ Zs) as C.

Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

Local Ltac is_keep_ac T := first [ is_arithZ T | lazymatch T with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell _ _ _ _ _ => idtac end ].
Local Ltac keep_ac :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_keep_ac T then fail else clear H
         end.
Local Ltac frame_cells_fast := first [ solve [ keep_ac; frame_cells ] | frame_cells ].
Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

(** the saved registers: ra, s0, s1, s2 - s11 at SP - 8 .. SP - 104 (both: the 112-byte frame; ASan 1.4 saved ra,
    s0 - s9 to SP - 88 in 96 bytes) *)
Definition FPSA (m : word -> option byte) (regs0 : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + -8) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 1))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + -16) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 8))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + -24) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 9))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + -32) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 18))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + -40) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 19))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + -48) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 20))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + -56) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 21))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + -64) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 22))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + -72) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 23))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + -80) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 24))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + -88) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 25))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + -96) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 26))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m (SP + -104) 8 (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs0 27)).

Lemma FPSA_write_other : forall m regs0 (b : Z) bs,
  FPSA m regs0 -> 0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 -> (SP <= b \/ b + Z.of_nat (length bs) <= SP - 112) ->
  112 <= SP <= 2 ^ 63 ->
  FPSA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw b) bs) regs0.
Proof using S p.    
  intros m regs0 b bs (C1 & C8 & C9 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25 & C26 & C27) Hb0 Hb1 Hd Hsp. unfold FPSA.
  repeat split; (apply cell_write_other; [assumption | lia | cbn; lia | lia | lia | cbn; lia]).
Qed.

Lemma FPSA_agree : forall F m m' regs0,
  FPSA m regs0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out F m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges F (SP - 112) 112 -> 112 <= SP -> SP <= 2 ^ 63 -> FPSA m' regs0.
Proof using S p.    
  intros F m m' regs0 (C1 & C8 & C9 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25 & C26 & C27) Hag Hd Hsp Hsp'. unfold FPSA.
  repeat split; (eapply (cell_agree_out s6a_segs F m m'); [exact Hag | intros x Hx; apply Hd; cbn in Hx; lia | lia | cbn; lia | assumption]).
Qed.

(** piece A: entry to the _tr_flush_bits call.  zlib 1.4 (mmap-port           ): strm in s4 (reg 20, `mv s4,a0`
    flush_pending+0x3c); was s3 (reg 19) *)
Definition FPREGSA0 (R : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SHBV /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (SP - 112).

(** piece A (both): the null and alignment checks of strm (+0x38, +0x44), the shadow check of strm->state, the call *)

(** piece C: _tr_flush_bits' return to the __asan_memcpy call, or to the epilogue when there is nothing to copy *)
Lemma fp_len_equa : forall X, 0 <= ds_pending X < 2 ^ 31 -> 0 <= cs_avail_out (ds_strm X) ->
  fp_len X = (if cs_avail_out (ds_strm X) <? ds_pending X then cs_avail_out (ds_strm X) else ds_pending X)
  /\ 0 <= fp_len X <= ds_pending X /\ fp_len X <= cs_avail_out (ds_strm X).
Proof using S p.    
  intros X Hp Ha. unfold fp_len. rewrite wrap32_mod, Z.mod_small by lia.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia.
Qed.

Definition fpa_pcA (X : deflate_state) (pz pc : word) : word := if fp_len X =? 0 then pz else pc.

Lemma zext32_smalla : forall a, 0 <= a < 2 ^ 32 -> (a * 2 ^ 32) mod 2 ^ 64 / 2 ^ 32 = a.
Proof using HUB. intros a Ha. rewrite Z.mod_small by lia. rewrite Z.div_mul by lia. reflexivity. Qed.

Definition FPINSA : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  [(8, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat); (18, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35%nat); (23, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880); (2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 33%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit (-112)))].

Definition FPREGSA (R : bvmap 5 word) : Prop :=
  FPREGSA0 R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 40) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm + 32)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 40) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((strm + 32) / 2 ^ 3 + 2147450880).

(** piece C (both): after the call, the null and alignment checks of the state (+0x74, +0x7c) in front of the
    ASan 1.4 code; when there is something to copy, strm + 24 goes to s6 and its shadow to s11 *)
Lemma fp_cA : forall regs m1 m X,
  DI m1 m X -> AF m -> FPREGSA0 regs ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending X < 2 ^ 31 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 32 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_out X <= PBL ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending + 0x74)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (fpa_pcA X ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending + 0x1ac)) : word) ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f___asan_memcpy) : word)) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ FPREGSA R
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DeflM.fp_len X <> 0 ->
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OUTB + Z.of_nat (length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_out_rev (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X)))) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (PB + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_out X)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DeflM.fp_len X) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DeflM.fp_len X)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 32) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 32) / 2 ^ 3 + 2147450880)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm + 24) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((strm + 24) / 2 ^ 3 + 2147450880)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending + 0xf4)) : word))
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [1; 9; 10; 11; 12; 19; 20; 21; 22; 24; 25; 26; 27]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAL HF HK96 HUB HWF.    
  intros regs m1 m X HDI HAF (P8 & P20 & P22 & P2) Hpd Hav Hpo. open_dia HDI HAF.
  pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof (ds6a_pending _ _ _ _ Hsc) as C40. pose proof (ds6a_pending_out _ _ _ _ Hsc) as C32.
  (* zlib 1.4: pending is read whole (`ld s3,0(s1)` flush_pending+0x84); 1.3.1 read its low word (cell_low4a) *)
  zs_cell Zs (@zsl_avail_out) Z32. zs_cell Zs (@zsl_next_out) Z24.
  unfold cell in C40, C32, Z32, Z24.
  destruct (fp_len_equa X ltac:(lia) ltac:(lia)) as (Efl & Hfl1 & Hfl2).
  assert (P2' : getr regs 2 = zw (SP + -112)) by (rewrite P2; f_equal; lia).
  unfold fpa_pcA.
  Local Ltac fpc_finA R Hms HR Hfr :=
    exists R; split; [exact Hms|]; split; [unfold FPREGSA, FPREGSA0, SHBV; repeat split; reg1 HR Hfr|];
    split; [first [intros Hc; exfalso; lia | intros _; repeat split; reg1 HR Hfr] | fr_weak Hfr].
  (* zlib 1.4: `bltu s3,a0` (s3 = pending, a0 = avail_out by `lwu`) is taken iff pending < avail_out; else
     `mv s3,a0`; then `beqz s3` *)
  destruct (Z.ltb_spec (ds_pending X) (cs_avail_out (ds_strm X))) as [Hlt|Hge].
  - assert (Ef : fp_len X = ds_pending X)
      by (rewrite Efl; destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia).
    rewrite Ef in *. clear Efl.
    pose proof (zext32_smalla (ds_pending X) ltac:(lia)) as Hzx.
    destruct (Z.eqb_spec (ds_pending X) 0) as [Hz|Hnz].
    + run_open_gen FPINSA 40%nat [false; false; false; false; true; true]
        [RVal (ELit 0); RVal (ELit 0); RVal (EVar 36); RVal (EVar 37)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
        [ds_pending X; cs_avail_out (ds_strm X); OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X].
      6: (fp_hide; obF_acc_cut).
      6-9: (try symexF_acc; try fp_unhide; scm).
      5: (fp_hide; L1SymSplitE1.l1sx_cut_sok).
      5-8: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
      4: (fp_hide; L1SymSplitE1.l1sx_ob_fb; try fp_unhide; scm).
      3: (fp_hide; L1SymSplitE1.l1sx_ob_vb; try fp_unhide; scm).
      2: (fp_hide; L1SymSplitE1.l1sx_ob_pins; try fp_unhide; scm).
      1: (fp_hide; L1SymSplitE1.l1sx_cut_sc).
      4-10: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
      3: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
      1-2: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
      fpc_finA R Hms HR Hfr.
    + run_open_gen FPINSA 50%nat [false; false; false; false; true; false; false; false]
        [RVal (ELit 0); RVal (ELit 0); RVal (EVar 36); RVal (EVar 37); RVal (ELit 0); RVal (ELit 0); RVal (EVar 38); RVal (EVar 39)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
        [ds_pending X; cs_avail_out (ds_strm X); OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X].
      6: (fp_hide; obF_acc_cut).
      6-13: (try symexF_acc; try fp_unhide; scm).
      5: (fp_hide; L1SymSplitE1.l1sx_cut_sok).
      10: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
      5-9: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
      4: (fp_hide; L1SymSplitE1.l1sx_ob_fb; try fp_unhide; scm).
      3: (fp_hide; L1SymSplitE1.l1sx_ob_vb; try fp_unhide; scm).
      2: (fp_hide; L1SymSplitE1.l1sx_ob_pins; try fp_unhide; scm).
      1: (fp_hide; L1SymSplitE1.l1sx_cut_sc).
      14-16: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
      13: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
      11-12: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
      4-10: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
      3: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
      1-2: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
      fpc_finA R Hms HR Hfr.
  - assert (Ef : fp_len X = cs_avail_out (ds_strm X))
      by (rewrite Efl; destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia).
    rewrite Ef in *. clear Efl.
    pose proof (zext32_smalla (cs_avail_out (ds_strm X)) ltac:(lia)) as Hzx.
    destruct (Z.eqb_spec (cs_avail_out (ds_strm X)) 0) as [Hz|Hnz].
    + run_open_gen FPINSA 40%nat [false; false; false; false; false; true]
        [RVal (ELit 0); RVal (ELit 0); RVal (EVar 36); RVal (EVar 37)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
        [ds_pending X; cs_avail_out (ds_strm X); OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X].
      6: (fp_hide; obF_acc_cut).
      6-9: (try symexF_acc; try fp_unhide; scm).
      5: (fp_hide; L1SymSplitE1.l1sx_cut_sok).
      5-8: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
      4: (fp_hide; L1SymSplitE1.l1sx_ob_fb; try fp_unhide; scm).
      3: (fp_hide; L1SymSplitE1.l1sx_ob_vb; try fp_unhide; scm).
      2: (fp_hide; L1SymSplitE1.l1sx_ob_pins; try fp_unhide; scm).
      1: (fp_hide; L1SymSplitE1.l1sx_cut_sc).
      4-10: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
      3: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
      1-2: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
      fpc_finA R Hms HR Hfr.
    + run_open_gen FPINSA 50%nat [false; false; false; false; false; false; false; false]
        [RVal (ELit 0); RVal (ELit 0); RVal (EVar 36); RVal (EVar 37); RVal (ELit 0); RVal (ELit 0); RVal (EVar 38); RVal (EVar 39)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
        [ds_pending X; cs_avail_out (ds_strm X); OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X].
      6: (fp_hide; obF_acc_cut).
      6-13: (try symexF_acc; try fp_unhide; scm).
      5: (fp_hide; L1SymSplitE1.l1sx_cut_sok).
      10: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
      5-9: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
      4: (fp_hide; L1SymSplitE1.l1sx_ob_fb; try fp_unhide; scm).
      3: (fp_hide; L1SymSplitE1.l1sx_ob_vb; try fp_unhide; scm).
      2: (fp_hide; L1SymSplitE1.l1sx_ob_pins; try fp_unhide; scm).
      1: (fp_hide; L1SymSplitE1.l1sx_cut_sc).
      14-16: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
      13: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
      11-12: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
      4-10: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
      3: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
      1-2: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
      fpc_finA R Hms HR Hfr.
Qed.

(** piece D: __asan_memcpy's return to the epilogue; the ASan code stores next_out, pending_out, total_out,
    avail_out, pending (and pending_out again when the buffer empties) in this order *)
Lemma le_bytes_sx32a : forall x, Z_to_le_bytes 4 (szwrap 32 x) = Z_to_le_bytes 4 x.
Proof using S p. intros x. apply DeflSlow6_1_free.Z_to_le_bytes_mod_eq. apply szwrap_eqm. lia. Qed.

Definition fp_towerA (M0 : word -> option byte) (X : deflate_state) (len : Z) : word -> option byte :=
  let olen := Z.of_nat (length (cs_out_rev (ds_strm X))) in
  let M1 := wbytes M0 (zw (strm + 24)) (Z_to_le_bytes 8 (OUTB + olen + len)) in
  let M2 := wbytes M1 (zw (S + 32)) (Z_to_le_bytes 8 (PB + ds_pending_out X + len)) in
  let M3 := wbytes M2 (zw (strm + 40)) (Z_to_le_bytes 8 (cs_total_out (ds_strm X) + len)) in
  let M4 := wbytes M3 (zw (strm + 32)) (Z_to_le_bytes 4 (cs_avail_out (ds_strm X) - len)) in
  let M5 := wbytes M4 (zw (S + 40)) (Z_to_le_bytes 8 (ds_pending X - len)) in
  if ds_pending X - len =? 0 then wbytes M5 (zw (S + 32)) (Z_to_le_bytes 8 PB) else M5.

(* both (             pilot 2): the length in s4 (reg 20), S + 32 in s5 (21), strm + 24 in s6 (22), the shadows of
   S + 40 / strm + 32 / S + 32 / strm + 24 in s8 / s9 / s10 / s11 (24 / 25 / 26 / 27) *)
Definition FPINSD : list (Z * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.expr) :=
  FPINSA ++ [(20, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 36%nat); (21, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 32)); (9, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 40));
             (19, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 32)); (22, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 24));
             (24, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 40)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880));
             (25, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 32)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880));
             (26, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 32%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 32)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880));
             (27, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EShr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EAdd (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 35%nat) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 24)) 3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.ELit 2147450880))].

(** piece D (both): next_out and pending_out each bumped under the three overflow checks and a shadow check of the
    store; then total_out, avail_out, pending (and pending_out again when the buffer empties), as in ASan 1.4 *)
Lemma fp_dA : forall regs m1 M0 X len,
  DI m1 M0 X -> AF M0 -> FPREGSA regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw len ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 32) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 32) / 2 ^ 3 + 2147450880) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm + 24) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((strm + 24) / 2 ^ 3 + 2147450880) ->
  0 < len <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending X < 2 ^ 31 -> len <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 32 ->
  0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_out X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending_out X + len <= PBL -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_total_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) < 2 ^ 64 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending + 0xf4)) : word) M0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending + 0x1ac)) : word) (fp_towerA M0 X len) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ FPREGSA R
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HAL HF HK96 HUB HWF.    
  intros regs m1 M0 X len HDI HAF ((P8 & P20 & P22 & P2) & P9 & P18 & P23 & P24) Q20 Q21 Q26 Q22 Q27
         Hlen Hpd Hav Hpo0 Hpo1 Htot.
  open_dia HDI HAF.
  pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof (ds6a_pending _ _ _ _ Hsc) as C40. pose proof (ds6a_pending_out _ _ _ _ Hsc) as C32.
  pose proof (ds6a_pending_buf _ _ _ _ Hsc) as C16.
  zs_cell Zs (@zsl_avail_out) Z32. zs_cell Zs (@zsl_next_out) Z24. zs_cell Zs (@zsl_total_out) Z40.
  unfold cell in C40, C32, C16, Z32, Z24, Z40.
  assert (P2' : getr regs 2 = zw (SP + -112)) by (rewrite P2; f_equal; lia).
  apartF 1%nat 6%nat A16.
  unfold fp_towerA.
  Local Ltac fpd_finA R Hms HR Hfr :=
    rewrite ?le_bytes_sx32a in Hms;
    exists R; split; [exact Hms|]; split; [unfold FPREGSA, FPREGSA0, SHBV; repeat split; reg1 HR Hfr | fr_weak Hfr].
  destruct (Z.eqb_spec (ds_pending X - len) 0) as [Hz|Hnz].
  - run_open_gen FPINSD 90%nat
      [false; false; false; false; false; false; false; false; false; false; false; false; false; false; false]
      [RVal (EVar 37); RVal (ELit 0); RVal (ELit 0); RVal (EVar 38); RVal (ELit 0); RVal (EVar 40);
       RVal (ELit 0); RVal (EVar 39); RVal (ELit 0); RVal (EVar 41); RVal (ELit 0); RVal (EVar 42)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 31); (42%nat, 2 ^ 63)]
      [len; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X; cs_avail_out (ds_strm X);
       cs_total_out (ds_strm X); ds_pending X; PB].
    6: (fp_hide; obF_acc_cut).
    18-25: (try symexF_acc; try fp_unhide; scm).
    6-17: (try symexF_acc; try fp_unhide; scm).
    5: (fp_hide; L1SymSplitE1.l1sx_cut_sok).
    14-17: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    10-13: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    5-9: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    4: (fp_hide; L1SymSplitE1.l1sx_ob_fb; try fp_unhide; scm).
    3: (fp_hide; L1SymSplitE1.l1sx_ob_vb; try fp_unhide; scm).
    2: (fp_hide; L1SymSplitE1.l1sx_ob_pins; try fp_unhide; scm).
    1: (fp_hide; L1SymSplitE1.l1sx_cut_sc).
    36-38: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    34-35: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    32-33: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    28-31: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    27: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    23-26: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    21-22: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    17-20: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    10-16: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    8-9: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    5-7: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    1-4: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    clear_aparts. (* both: the bumps are len + base (ASan base + len) *)
    rewrite (Z.add_comm len (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))))), (Z.add_comm len (PB + ds_pending_out X)) in Hms.
    fpd_finA R Hms HR Hfr.
  - run_open_gen FPINSD 90%nat
      [false; false; false; false; false; false; false; false; false; false; false; false; true]
      [RVal (EVar 37); RVal (ELit 0); RVal (ELit 0); RVal (EVar 38); RVal (ELit 0); RVal (EVar 40);
       RVal (ELit 0); RVal (EVar 39); RVal (ELit 0); RVal (EVar 41)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 31); (42%nat, 2 ^ 63)]
      [len; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X; cs_avail_out (ds_strm X);
       cs_total_out (ds_strm X); ds_pending X; PB].
    6: (fp_hide; obF_acc_cut).
    17-21: (try symexF_acc; try fp_unhide; scm).
    6-16: (try symexF_acc; try fp_unhide; scm).
    5: (fp_hide; L1SymSplitE1.l1sx_cut_sok).
    14-16: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    10-13: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    5-9: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    4: (fp_hide; L1SymSplitE1.l1sx_ob_fb; try fp_unhide; scm).
    3: (fp_hide; L1SymSplitE1.l1sx_ob_vb; try fp_unhide; scm).
    2: (fp_hide; L1SymSplitE1.l1sx_ob_pins; try fp_unhide; scm).
    1: (fp_hide; L1SymSplitE1.l1sx_cut_sc).
    30-31: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    28-29: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    27: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    23-26: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    21-22: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    17-20: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    10-16: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    8-9: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    5-7: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    1-4: (L1SymSplitE1.l1sx_go; try fp_unhide; scm).
    clear_aparts.
    rewrite (Z.add_comm len (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))))), (Z.add_comm len (PB + ds_pending_out X)) in Hms.
    fpd_finA R Hms HR Hfr.
Qed.

End Walk.
End FXG.
