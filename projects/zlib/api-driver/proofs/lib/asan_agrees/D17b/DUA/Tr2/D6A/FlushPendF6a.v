(*            (shared C5               , rules               ):                                ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 bbcb1dabf5b1669039e41db0b62f2993 *)
(*                    (ASan deflate side, footprint form;                  /       ): FlushPend6a.call_fpA replayed
   through E1/SymEx2F's symexF: flush_pending on the dsl ASan image over the ASan kit (DeflKit6a's DI with
   DeflKitA6a's AF6a) and the kit's footprint DeflKitF6a.DKF, calling _tr_flush_bits and __asan_memcpy through
   DeflKitF6a.call_bits6aF / call_amc6aF. The ASan code (AddrA.f_flush_pending, 504 bytes) saves ra and s0 - s10 in a
   96-byte frame, keeps the shadow base in s6, checks every state / z_stream access against the shadow (14 checks;
   each byte is 0 over AF6a's shz0 facts, so no report is reached), and copies with __asan_memcpy. Each access of a
   run is placed in one of DKF's facts by symexF_acc_hook0 below.
   zlib 1.4 (mmap-port           , the driver's 1.4 ASan image, flush_pending        , 488 bytes): the frame is still
   96 bytes but saves ra and s0 - s9 only (no s10:         ..        ); strm is kept in s4 (`mv s4,a0`        ), the
   length in s3 (`ld s3,0(s1)`        , `bltu s3,a0`        , `mv s3,a0`        ), S + 32 in s5 (`add s5,s0,32`
          ); the length test is now pending < avail_out (taken) on a zero-extended avail_out (`lwu`        ). The
   pieces' pcs (+0x60, +0xd4, +0x15c), the reads and the store order are as before. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitF6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Lemma cell_low4a : forall segs m a v, cell segs m a 8 v -> 0 <= a -> a + 8 <= 2 ^ 64 -> cell segs m a 4 v.
Proof.
  intros segs m a v H Ha Ha8. unfold cell in *.
  pose proof (rdn_firstn segs m 8 (zw a) _ 4 H ltac:(lia)) as H4. exact H4.
Qed.

(* the symex configuration: the runs stop at the two calls, their returns and the epilogue *)
Definition fpCA : cfg :=
  CFG [] [] [EVar 1%nat; EVar 36%nat]
      [(addr! (AddrA.f_flush_pending + 0x60)); (addr! (AddrA.f_flush_pending + 0xd4)); (addr! (AddrA.f_flush_pending + 0x15c));
       AddrA.f__tr_flush_bits; AddrA.f___asan_memcpy] [].

(* the shadow base the code keeps in s6 *)
Definition SHBV : Z := 2147450880.

(** pointwise facts about wbytes: the composition reorders flush_pending's tail stores into fp_finish's order *)
Lemma wbytes_local : forall bs (m m' : word -> option byte) (a x : word),
  m x = m' x -> wbytes m a bs x = wbytes m' a bs x.
Proof.
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.

Lemma wbytes_in_ext : forall bs (m m' : word -> option byte) (a : Z) (x : word),
  0 <= a -> a + Z.of_nat (length bs) <= 2 ^ 64 -> a <= bv_unsigned x < a + Z.of_nat (length bs) ->
  wbytes m (zw a) bs x = wbytes m' (zw a) bs x.
Proof.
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
Proof.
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
Proof.
  intros Y a b c A B C x Ha0 Ha1 Hb0 Hb1 Hc0 Hc1 Dab Dac Dbc.
  rewrite (wbytes_comm_pt (wbytes Y (zw a) A) b c B C x) by lia.
  rewrite (wbytes_local B (wbytes (wbytes Y (zw a) A) (zw c) C) (wbytes (wbytes Y (zw c) C) (zw a) A) (zw b) x)
    by (apply wbytes_comm_pt; lia).
  apply wbytes_comm_pt; lia.
Qed.

Lemma agree_out_wbytes2 : forall F (m m' : word -> option byte) (a : word) bs,
  agree_out F m m' -> agree_out F (wbytes m a bs) (wbytes m' a bs).
Proof. intros F m m' a bs H x Hx. apply wbytes_local. exact (H x Hx). Qed.

Lemma grows_wbytes2 : forall bs (m m' : word -> option byte) (a : word),
  (forall x, m x <> None -> m' x <> None) -> forall x, wbytes m a bs x <> None -> wbytes m' a bs x <> None.
Proof.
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
(* the frame (96) and __asan_memcpy's window (4096) below it fit in the free window *)
Hypothesis HK96 : FR + 96 + 4096 <= K.
Hypothesis TFBITS : tr_flush_bits_run6aF.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Hypothesis HF : DKF RNG K S sp p zp ds.
Let HH : DKH ROM mem S p zp ds flush ra sp K FR := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (AF6a S p zp ds sp K FR).

Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

(* DKF's facts as this walk's accesses meet them: the frame below SP, the state's and the z_stream's fields and their
   shadow bytes (in symex's form), and the image (the shadow-base cells) *)
Lemma FRf : rng RNG (sp - K) K.
Proof. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo).
Proof. exact (proj1 (dkf_open _ _ _ _ _ _ _ HF)). Qed.
Lemma FRs : rng RNG S 5968.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & H & _). exact H. Qed.
Lemma FRz : rng RNG strm 112.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRsd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _). unfold ds6_SIZE in HS.
  exact (wsr_divK RNG S 5968 ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRzd : rng RNG (strm / 2 ^ 3 + 2147450880) ((strm + 112 - 1) / 2 ^ 3 - strm / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & _ & Hz & _). unfold zsl_SIZE in Hz.
  exact (wsr_divK RNG strm 112 ltac:(lia) ltac:(lia) H).
Qed.

Local Ltac div_lia0 :=
  repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
  Z.div_mod_to_equations; lia.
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

Local Ltac run_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (fVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs fpCA fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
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
  assert (G1' : rdn s6a_segs _ (zw (0 + AddrA.a_flush_pending_1)) 8 = Some (Z_to_le_bytes 8 AddrA.d___asan_shadow_memory_dynamic_address)) by exact G1;
  assert (G2' : rdn s6a_segs _ (zw (0 + AddrA.d___asan_shadow_memory_dynamic_address)) 8 = Some (Z_to_le_bytes 8 2147450880)) by exact G2.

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

Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

(** the saved registers: ra, s0, s1, s2 - s9 at SP - 8 .. SP - 88.  zlib 1.4 (mmap-port           ): s10 is not
    saved (        ..         store ra, s0 - s9; the slot at SP - 96 stays unused); was ra, s0 - s10 to SP - 96 *)
Definition FPSA (m : word -> option byte) (regs0 : bvmap 5 word) : Prop :=
  cell s6a_segs m (SP + -8) 8 (bv_unsigned (getr regs0 1))
  /\ cell s6a_segs m (SP + -16) 8 (bv_unsigned (getr regs0 8))
  /\ cell s6a_segs m (SP + -24) 8 (bv_unsigned (getr regs0 9))
  /\ cell s6a_segs m (SP + -32) 8 (bv_unsigned (getr regs0 18))
  /\ cell s6a_segs m (SP + -40) 8 (bv_unsigned (getr regs0 19))
  /\ cell s6a_segs m (SP + -48) 8 (bv_unsigned (getr regs0 20))
  /\ cell s6a_segs m (SP + -56) 8 (bv_unsigned (getr regs0 21))
  /\ cell s6a_segs m (SP + -64) 8 (bv_unsigned (getr regs0 22))
  /\ cell s6a_segs m (SP + -72) 8 (bv_unsigned (getr regs0 23))
  /\ cell s6a_segs m (SP + -80) 8 (bv_unsigned (getr regs0 24))
  /\ cell s6a_segs m (SP + -88) 8 (bv_unsigned (getr regs0 25)).

Lemma FPSA_write_other : forall m regs0 (b : Z) bs,
  FPSA m regs0 -> 0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 -> (SP <= b \/ b + Z.of_nat (length bs) <= SP - 96) ->
  96 <= SP <= 2 ^ 63 ->
  FPSA (wbytes m (zw b) bs) regs0.
Proof.
  intros m regs0 b bs (C1 & C8 & C9 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25) Hb0 Hb1 Hd Hsp. unfold FPSA.
  repeat split; (apply cell_write_other; [assumption | lia | cbn; lia | lia | lia | cbn; lia]).
Qed.

Lemma FPSA_agree : forall F m m' regs0,
  FPSA m regs0 -> agree_out F m m' -> disj_franges F (SP - 96) 96 -> 96 <= SP -> SP <= 2 ^ 63 -> FPSA m' regs0.
Proof.
  intros F m m' regs0 (C1 & C8 & C9 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25) Hag Hd Hsp Hsp'. unfold FPSA.
  repeat split; (eapply (cell_agree_out s6a_segs F m m'); [exact Hag | intros x Hx; apply Hd; cbn in Hx; lia | lia | cbn; lia | assumption]).
Qed.

(** piece A: entry to the _tr_flush_bits call.  zlib 1.4 (mmap-port           ): strm in s4 (reg 20, `mv s4,a0`
           ); was s3 (reg 19) *)
Definition FPREGSA0 (R : bvmap 5 word) : Prop :=
  getr R 8 = zw S /\ getr R 20 = zw strm /\ getr R 22 = zw SHBV /\ getr R 2 = zw (SP - 96).

Lemma fp_aA : forall regs m1 m X,
  DI m1 m X -> AF m -> getr regs 10 = zw strm -> getr regs 2 = zw SP ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f_flush_pending) : word) m s6a_rom)
                    (mkst R ((waddr! AddrA.f__tr_flush_bits) : word) M s6a_rom)
    /\ DI m1 M X /\ AF M /\ FPSA M regs
    /\ FPREGSA0 R /\ getr R 10 = zw S /\ getr R 1 = ((waddr! (AddrA.f_flush_pending + 0x60)) : word)
    /\ (forall r : reg, reg_in r [1; 2; 8; 10; 11; 20; 22]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HAF P10 P2. open_dia HDI HAF.
  zs_cell Zs (@zsl_state) C56. unfold cell in C56.
  pose proof (u64_range (getr regs 1)) as U1. pose proof (u64_range (getr regs 8)) as U8. pose proof (u64_range (getr regs 9)) as U9.
  pose proof (u64_range (getr regs 18)) as U18. pose proof (u64_range (getr regs 19)) as U19.
  pose proof (u64_range (getr regs 20)) as U20. pose proof (u64_range (getr regs 21)) as U21.
  pose proof (u64_range (getr regs 22)) as U22. pose proof (u64_range (getr regs 23)) as U23.
  pose proof (u64_range (getr regs 24)) as U24. pose proof (u64_range (getr regs 25)) as U25.
  apartF 0%nat 6%nat A06.
  run_gen [(10, EVar 35%nat); (2, EVar 33%nat)] 40%nat [false]
    [RVal (ELit AddrA.d___asan_shadow_memory_dynamic_address); RVal (ELit 2147450880); RVal (ELit 0); RVal (EVar 32)] NoBounds (@nil Z).
  dia_frames HDI HAF X ltac:(lazymatch type of Hms with mstepsF _ _ _ (mkst _ _ ?M _) => M end).
  ex2. split; [exact Hms|]. split; [the_DI|]. split; [the_AF|].
  split; [unfold FPSA; repeat split; frame_cells|].
  split; [unfold FPREGSA0, SHBV; repeat split; reg1 HR Hfr|].
  repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(** piece C: _tr_flush_bits' return to the __asan_memcpy call, or to the epilogue when there is nothing to copy *)
Lemma fp_len_equa : forall X, 0 <= ds_pending X < 2 ^ 31 -> 0 <= cs_avail_out (ds_strm X) ->
  fp_len X = (if cs_avail_out (ds_strm X) <? ds_pending X then cs_avail_out (ds_strm X) else ds_pending X)
  /\ 0 <= fp_len X <= ds_pending X /\ fp_len X <= cs_avail_out (ds_strm X).
Proof.
  intros X Hp Ha. unfold fp_len. rewrite wrap32_mod, Z.mod_small by lia.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia.
Qed.

Definition fpa_pcA (X : deflate_state) (pz pc : word) : word := if fp_len X =? 0 then pz else pc.

Lemma zext32_smalla : forall a, 0 <= a < 2 ^ 32 -> (a * 2 ^ 32) mod 2 ^ 64 / 2 ^ 32 = a.
Proof. intros a Ha. rewrite Z.mod_small by lia. rewrite Z.div_mul by lia. reflexivity. Qed.

Definition FPINSA : list (Z * expr) :=
  [(8, EVar 32%nat); (20, EVar 35%nat); (22, ELit 2147450880); (2, EAdd (EVar 33%nat) (ELit (-96)))].

Definition FPREGSA (R : bvmap 5 word) : Prop :=
  FPREGSA0 R /\ getr R 9 = zw (S + 40) /\ getr R 18 = zw (strm + 32)
  /\ getr R 23 = zw ((S + 40) / 2 ^ 3 + 2147450880) /\ getr R 24 = zw ((strm + 32) / 2 ^ 3 + 2147450880).

Lemma fp_cA : forall regs m1 m X,
  DI m1 m X -> AF m -> FPREGSA0 regs ->
  0 <= ds_pending X < 2 ^ 31 -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 -> 0 <= ds_pending_out X <= PBL ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_flush_pending + 0x60)) : word) m s6a_rom)
           (mkst R (fpa_pcA X ((waddr! (AddrA.f_flush_pending + 0x15c)) : word) ((waddr! AddrA.f___asan_memcpy) : word)) m s6a_rom)
    /\ FPREGSA R
    /\ (fp_len X <> 0 ->
        getr R 10 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) /\ getr R 11 = zw (PB + ds_pending_out X)
        /\ getr R 12 = zw (fp_len X) /\ getr R 19 = zw (fp_len X)
        /\ getr R 21 = zw (S + 32) /\ getr R 25 = zw ((S + 32) / 2 ^ 3 + 2147450880)
        /\ getr R 1 = ((waddr! (AddrA.f_flush_pending + 0xd4)) : word))
    /\ (forall r : reg, reg_in r [1; 9; 10; 11; 12; 18; 19; 21; 23; 24; 25]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HDI HAF (P8 & P20 & P22 & P2) Hpd Hav Hpo. open_dia HDI HAF.
  pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof (ds6a_pending _ _ _ _ Hsc) as C40. pose proof (ds6a_pending_out _ _ _ _ Hsc) as C32.
  (* zlib 1.4: pending is read whole (`ld s3,0(s1)`        ); 1.3.1 read its low word (cell_low4a) *)
  zs_cell Zs (@zsl_avail_out) Z32. zs_cell Zs (@zsl_next_out) Z24.
  unfold cell in C40, C32, Z32, Z24.
  destruct (fp_len_equa X ltac:(lia) ltac:(lia)) as (Efl & Hfl1 & Hfl2).
  assert (P2' : getr regs 2 = zw (SP + -96)) by (rewrite P2; f_equal; lia).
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
    + run_gen FPINSA 40%nat [false; false; true; true]
        [RVal (ELit 0); RVal (ELit 0); RVal (EVar 36); RVal (EVar 37)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
        [ds_pending X; cs_avail_out (ds_strm X); OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X].
      fpc_finA R Hms HR Hfr.
    + run_gen FPINSA 50%nat [false; false; true; false; false; false]
        [RVal (ELit 0); RVal (ELit 0); RVal (EVar 36); RVal (EVar 37); RVal (ELit 0); RVal (ELit 0); RVal (EVar 38); RVal (EVar 39)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
        [ds_pending X; cs_avail_out (ds_strm X); OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X].
      fpc_finA R Hms HR Hfr.
  - assert (Ef : fp_len X = cs_avail_out (ds_strm X))
      by (rewrite Efl; destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)); lia).
    rewrite Ef in *. clear Efl.
    pose proof (zext32_smalla (cs_avail_out (ds_strm X)) ltac:(lia)) as Hzx.
    destruct (Z.eqb_spec (cs_avail_out (ds_strm X)) 0) as [Hz|Hnz].
    + run_gen FPINSA 40%nat [false; false; false; true]
        [RVal (ELit 0); RVal (ELit 0); RVal (EVar 36); RVal (EVar 37)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
        [ds_pending X; cs_avail_out (ds_strm X); OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X].
      fpc_finA R Hms HR Hfr.
    + run_gen FPINSA 50%nat [false; false; false; false; false; false]
        [RVal (ELit 0); RVal (ELit 0); RVal (EVar 36); RVal (EVar 37); RVal (ELit 0); RVal (ELit 0); RVal (EVar 38); RVal (EVar 39)]
        [(36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64)]
        [ds_pending X; cs_avail_out (ds_strm X); OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X].
      fpc_finA R Hms HR Hfr.
Qed.

(** piece D: __asan_memcpy's return to the epilogue; the ASan code stores next_out, pending_out, total_out,
    avail_out, pending (and pending_out again when the buffer empties) in this order *)
Lemma le_bytes_sx32a : forall x, Z_to_le_bytes 4 (szwrap 32 x) = Z_to_le_bytes 4 x.
Proof. intros x. apply DeflSlow6_1_free.Z_to_le_bytes_mod_eq. apply szwrap_eqm. lia. Qed.

Definition fp_towerA (M0 : word -> option byte) (X : deflate_state) (len : Z) : word -> option byte :=
  let olen := Z.of_nat (length (cs_out_rev (ds_strm X))) in
  let M1 := wbytes M0 (zw (strm + 24)) (Z_to_le_bytes 8 (OUTB + olen + len)) in
  let M2 := wbytes M1 (zw (S + 32)) (Z_to_le_bytes 8 (PB + ds_pending_out X + len)) in
  let M3 := wbytes M2 (zw (strm + 40)) (Z_to_le_bytes 8 (cs_total_out (ds_strm X) + len)) in
  let M4 := wbytes M3 (zw (strm + 32)) (Z_to_le_bytes 4 (cs_avail_out (ds_strm X) - len)) in
  let M5 := wbytes M4 (zw (S + 40)) (Z_to_le_bytes 8 (ds_pending X - len)) in
  if ds_pending X - len =? 0 then wbytes M5 (zw (S + 32)) (Z_to_le_bytes 8 PB) else M5.

(* zlib 1.4 (mmap-port           ): the length in s3 (reg 19), S + 32 in s5 (reg 21); was 21 / 26 and 20 *)
Definition FPINSD : list (Z * expr) :=
  FPINSA ++ [(19, EVar 36%nat); (21, EAdd (EVar 32%nat) (ELit 32)); (9, EAdd (EVar 32%nat) (ELit 40));
             (18, EAdd (EVar 35%nat) (ELit 32));
             (23, EAdd (EShr (EAdd (EVar 32%nat) (ELit 40)) 3) (ELit 2147450880));
             (24, EAdd (EShr (EAdd (EVar 35%nat) (ELit 32)) 3) (ELit 2147450880));
             (25, EAdd (EShr (EAdd (EVar 32%nat) (ELit 32)) 3) (ELit 2147450880))].

Lemma fp_dA : forall regs m1 M0 X len,
  DI m1 M0 X -> AF M0 -> FPREGSA regs -> getr regs 19 = zw len ->
  getr regs 21 = zw (S + 32) -> getr regs 25 = zw ((S + 32) / 2 ^ 3 + 2147450880) ->
  0 < len <= ds_pending X -> ds_pending X < 2 ^ 31 -> len <= cs_avail_out (ds_strm X) < 2 ^ 32 ->
  0 <= ds_pending_out X -> ds_pending_out X + len <= PBL -> 0 <= cs_total_out (ds_strm X) < 2 ^ 64 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_flush_pending + 0xd4)) : word) M0 s6a_rom)
           (mkst R ((waddr! (AddrA.f_flush_pending + 0x15c)) : word) (fp_towerA M0 X len) s6a_rom)
    /\ FPREGSA R
    /\ (forall r : reg, reg_in r [10; 11]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 M0 X len HDI HAF ((P8 & P20 & P22 & P2) & P9 & P18 & P23 & P24) Q19 Q21 Q25
         Hlen Hpd Hav Hpo0 Hpo1 Htot.
  open_dia HDI HAF.
  pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof (ds6a_pending _ _ _ _ Hsc) as C40. pose proof (ds6a_pending_out _ _ _ _ Hsc) as C32.
  pose proof (ds6a_pending_buf _ _ _ _ Hsc) as C16.
  zs_cell Zs (@zsl_avail_out) Z32. zs_cell Zs (@zsl_next_out) Z24. zs_cell Zs (@zsl_total_out) Z40.
  unfold cell in C40, C32, C16, Z32, Z24, Z40.
  assert (P2' : getr regs 2 = zw (SP + -96)) by (rewrite P2; f_equal; lia).
  apartF 1%nat 6%nat A16.
  unfold fp_towerA.
  Local Ltac fpd_finA R Hms HR Hfr :=
    rewrite ?le_bytes_sx32a in Hms;
    exists R; split; [exact Hms|]; split; [unfold FPREGSA, FPREGSA0, SHBV; repeat split; reg1 HR Hfr | fr_weak Hfr].
  destruct (Z.eqb_spec (ds_pending X - len) 0) as [Hz|Hnz].
  - run_gen FPINSD 60%nat [false; false; false; false; false; false]
      [RVal (EVar 37); RVal (EVar 38); RVal (ELit 0); RVal (EVar 40); RVal (ELit 0); RVal (EVar 39); RVal (ELit 0);
       RVal (EVar 41); RVal (ELit 0); RVal (ELit 0); RVal (EVar 42)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 31); (42%nat, 2 ^ 63)]
      [len; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X; cs_avail_out (ds_strm X);
       cs_total_out (ds_strm X); ds_pending X; PB].
    clear_aparts. fpd_finA R Hms HR Hfr.
  - run_gen FPINSD 60%nat [false; false; false; true]
      [RVal (EVar 37); RVal (EVar 38); RVal (ELit 0); RVal (EVar 40); RVal (ELit 0); RVal (EVar 39); RVal (ELit 0);
       RVal (EVar 41)]
      [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 31); (42%nat, 2 ^ 63)]
      [len; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X; cs_avail_out (ds_strm X);
       cs_total_out (ds_strm X); ds_pending X; PB].
    clear_aparts. fpd_finA R Hms HR Hfr.
Qed.

(** piece E: the epilogue restores ra and s0 - s9 from the frame and returns (zlib 1.4,         ..        ; s10 is
    neither saved nor restored, so it is kept as every other unsaved register) *)
Lemma fp_eA : forall regs (regs0 : bvmap 5 word) m (r : word),
  FPSA m regs0 -> getr regs 2 = zw (SP - 96) -> getr regs0 1 = r -> ret_ok r ->
  K <= sp <= 2 ^ 63 -> 0 <= FR -> FR + 96 <= K ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_flush_pending + 0x15c)) : word) m s6a_rom) (mkst R r m s6a_rom)
    /\ getr R 2 = zw SP /\ getr R 1 = r
    /\ getr R 8 = getr regs0 8 /\ getr R 9 = getr regs0 9 /\ getr R 18 = getr regs0 18 /\ getr R 19 = getr regs0 19
    /\ getr R 20 = getr regs0 20 /\ getr R 21 = getr regs0 21 /\ getr R 22 = getr regs0 22 /\ getr R 23 = getr regs0 23
    /\ getr R 24 = getr regs0 24 /\ getr R 25 = getr regs0 25
    /\ (forall r' : reg, reg_in r' [1; 2; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25]%bv = false -> getr R r' = getr regs r').
Proof.
  intros regs regs0 m r (C1 & C8 & C9 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25) P2 P1 Hret Hsp HFR HK.
  rewrite P1 in C1.
  unfold cell in C1, C8, C9, C18, C19, C20, C21, C22, C23, C24, C25.
  pose proof (u64_range r) as U1. pose proof (u64_range (getr regs0 8)) as U8. pose proof (u64_range (getr regs0 9)) as U9.
  pose proof (u64_range (getr regs0 18)) as U18. pose proof (u64_range (getr regs0 19)) as U19.
  pose proof (u64_range (getr regs0 20)) as U20. pose proof (u64_range (getr regs0 21)) as U21.
  pose proof (u64_range (getr regs0 22)) as U22. pose proof (u64_range (getr regs0 23)) as U23.
  pose proof (u64_range (getr regs0 24)) as U24. pose proof (u64_range (getr regs0 25)) as U25.
  assert (P2' : getr regs 2 = zw (SP + -96)) by (rewrite P2; f_equal; lia).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp0 & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  run_gen [(2, EAdd (EVar 33%nat) (ELit (-96)))] 30%nat NoDirs
    [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42);
     RVal (EVar 43); RVal (EVar 44); RVal (EVar 45); RVal (EVar 46)]
    [(36%nat, 2 ^ 64); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64);
     (42%nat, 2 ^ 64); (43%nat, 2 ^ 64); (44%nat, 2 ^ 64); (45%nat, 2 ^ 64); (46%nat, 2 ^ 64)]
    [bv_unsigned r; bv_unsigned (getr regs0 8); bv_unsigned (getr regs0 9); bv_unsigned (getr regs0 18);
     bv_unsigned (getr regs0 19); bv_unsigned (getr regs0 20); bv_unsigned (getr regs0 21); bv_unsigned (getr regs0 22);
     bv_unsigned (getr regs0 23); bv_unsigned (getr regs0 24); bv_unsigned (getr regs0 25)].
  exists R. split; [exact Hms|].
  repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(** the whole call *)
Definition FP_CLOB6a : list reg := [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.

Definition fp_preA (X : deflate_state) : Prop :=
  let X1 := tr_flush_bits X in
  BINV PBL X /\ 0 <= ds_pending X1 <= PBL /\ ds_pending X1 < 2 ^ 31 /\ 0 <= ds_pending_out X1
  /\ ds_pending_out X1 + fp_len X1 <= PBL
  /\ 0 <= cs_avail_out (ds_strm X1) < 2 ^ 32 /\ 0 <= cs_total_out (ds_strm X1) < 2 ^ 64.

Local Ltac regback :=
  repeat (first
    [ reflexivity
    | assumption
    | symmetry; assumption
    | lazymatch goal with |- getr ?RA ?r = _ =>
        first [ match goal with H : forall x : reg, reg_in x _ = false -> getr RA x = getr _ x |- _ => rewrite (H r) by reflexivity end
              | match goal with H : getr RA r = _ |- _ => rewrite H end ]
      end
    | lazymatch goal with |- _ = getr ?RB ?r => match goal with H : getr RB r = _ |- _ => rewrite H end end ]).
Local Ltac reg_frame :=
  let r := fresh "r" in let Hr := fresh "Hr" in let E := fresh "E" in
  intros r Hr; pose proof (CalleeKits6_free.reg_enum r) as E; unfold CalleeKits6_free.all_regs in E; cbn [In] in E;
  repeat (destruct E as [<-|E]; [first [discriminate Hr | solve [regback] | solve [unfold getr; cbn; reflexivity]] |]); destruct E.

(* DI on pointwise-equal memories *)
Lemma DI_ext6a : forall m1 M M' X, DI m1 M X -> (forall x, M' x = M x) -> DI m1 M' X.
Proof.
  intros m1 M M' X HDI E.
  apply (DI_agree6a ROM mem S p zp ds flush ra sp K FR HA m1 M M' X [] HDI).
  - intros x _. exact (E x).
  - intros x [].
  - intros x [].
  - intros x Hx. rewrite E. exact Hx.
Qed.

Theorem call_fpA : forall regs m1 m X (r : word),
  DI m1 m X -> AF m -> getr regs 10 = zw strm -> getr regs 2 = zw SP -> getr regs 1 = r -> ret_ok r -> fp_preA X ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f_flush_pending) : word) m s6a_rom) (mkst R r M s6a_rom)
    /\ DI m1 M (flush_pending X) /\ AF M
    /\ getr R 2 = zw SP /\ getr R 1 = r
    /\ (forall r' : reg, reg_in r' FP_CLOB6a = false -> getr R r' = getr regs r').
Proof.
  intros regs m1 m X r HDI HAF P10 P2 P1 Hret (HBI & Hp1 & Hp31 & Hpo0 & Hpo1 & Hav & Htot).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (wf_lbs _ HWF) as Wlbs. unfold HIGHMEM_LO in HHI.
  (* piece A *)
  destruct (fp_aA regs m1 m X HDI HAF P10 P2) as (R1 & M1 & Hms1 & HDI1 & HAF1 & HFPS1 & FR1 & A10 & A1 & Hfr1).
  pose proof FR1 as (F8 & F20 & F22 & F2).
  (* _tr_flush_bits *)
  destruct (call_bits6aF ROM mem S p zp ds flush ra sp K FR RNG HA HF TFBITS R1 m1 M1 X
              ((waddr! (AddrA.f_flush_pending + 0x60)) : word) (SP - 96)
              HDI1 HAF1 ltac:(apply ret_ok_even; reflexivity) HBI ltac:(lia) ltac:(unfold FB_FRAME6a; lia) A10 A1 F2)
    as (R2 & M2 & Hms2 & HDI2 & HAF2 & Hfr2 & Hag2).
  assert (HFPS2 : FPSA M2 regs).
  { apartF 0%nat 1%nat A01. apartF 0%nat 5%nat A05.
    eapply (FPSA_agree _ M1 M2 regs HFPS1 Hag2); [| lia | lia].
    unfold Fbits6a, FB_FRAME6a. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; unfold ds6_SIZE in *; lia. }
  set (X1 := tr_flush_bits X) in *.
  assert (FR2 : FPREGSA0 R2).
  { unfold FPREGSA0. rewrite !Hfr2 by reflexivity. repeat split; assumption. }
  pose proof (fp_len_equa X1 ltac:(lia) ltac:(lia)) as (_ & Gfl1 & Gfl2).
  (* piece C *)
  destruct (fp_cA R2 m1 M2 X1 HDI2 HAF2 FR2 ltac:(lia) ltac:(lia) ltac:(lia)) as (R3 & Hms3 & FR3 & Hnz3 & Hfr3).
  rewrite DeflM.flush_pending_eq. cbv zeta. fold X1. unfold fpa_pcA in Hms3.
  pose proof FR3 as ((G8 & G20 & G22 & G2) & G9 & G18 & G23 & G24).
  destruct (fp_len X1 =? 0) eqn:Efl.
  - (* nothing to copy: piece E *)
    destruct (fp_eA R3 regs M2 r HFPS2 G2 P1 Hret ltac:(lia) ltac:(lia) ltac:(lia))
      as (R4 & Hms4 & B2 & B1 & B8 & B9 & B18 & B19 & B20 & B21 & B22 & B23 & B24 & B25 & Hfr4).
    exists R4, M2. split.
    { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
      eapply mstepsF_trans; [exact Hms3 | exact Hms4]. }
    split; [exact HDI2|]. split; [exact HAF2|]. split; [exact B2|]. split; [exact B1|].
    unfold FP_CLOB6a. reg_frame.
  - apply Z.eqb_neq in Efl. destruct (Hnz3 Efl) as (B10 & B11 & B12 & B19 & B21 & B25 & B1).
    pose proof (fp_len_equa X1 ltac:(lia) ltac:(lia)) as (_ & Hfl1 & Hfl2).
    remember (Z.to_nat (fp_len X1)) as n eqn:En. assert (EL : fp_len X1 = Z.of_nat n) by lia. rewrite EL in *.
    (* __asan_memcpy *)
    destruct (call_amc6aF ROM mem S p zp ds flush ra sp K FR RNG HA HF AMEMCPY R3 m1 M2 X1 n
                ((waddr! (AddrA.f_flush_pending + 0xd4)) : word) (SP - 96)
                HDI2 HAF2 ltac:(apply ret_ok_even; reflexivity) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold AM_STK; lia)
                B1 G2 B10 B11 B12)
      as (R4 & M3' & Hms4 & Hag4 & C10 & C2 & Hfr4 & HGR4).
    set (olen := Z.of_nat (length (cs_out_rev (ds_strm X1)))) in *.
    set (bs := fbytes (arr_get (ds_pending_buf X1)) (ds_pending_out X1) n) in *.
    set (M3 := wbytes M2 (zw (OUTB + olen)) bs) in *.
    assert (LB : Z.of_nat (length bs) = Z.of_nat n) by (subst bs; rewrite fbytes_length; reflexivity).
    pose proof HDI2 as (_ & (_ & _ & _ & _ & _ & _ & _ & HC2) & _).
    pose proof HC2 as (_ & _ & _ & _ & Eout & Hao & Hol).
    apartF 0%nat 7%nat A07. apartF 0%nat 1%nat A01. apartF 0%nat 6%nat A06. apartF 1%nat 6%nat A16.
    assert (HDI3 : DI M3 M3 X1).
    { apply (DI_out_self _ _ _ _ _ _ _ _ _ _ _ HH m1 M2 X1 bs HDI2). lia. }
    assert (HAF3 : AF M3).
    { apply (AF_wbytes_out _ _ _ _ _ _ _ _ _ _ _ HA M2 (OUTB + olen) bs HAF2); lia. }
    assert (WIN : forall x, in_franges [(SP - 96 - AM_STK, AM_STK)] x -> sp - K <= x < sp - FR)
      by (intros x [Hx|[]]; unfold AM_STK in *; lia).
    assert (HG3 : forall x, M3 x <> None -> M3' x <> None).
    { intros x Hx. destruct (in_franges_dec [(SP - 96 - AM_STK, AM_STK)] (bv_unsigned x)) as [Hin|Hout].
      - apply HGR4. subst M3. cbn in Hin. unfold AM_STK in Hin.
        rewrite (wbytes_inside M2 (OUTB + olen) bs x) in Hx; [exact Hx | lia | lia | lia].
      - rewrite (Hag4 x Hout). exact Hx. }
    assert (HDI3' : DI M3 M3' X1).
    { apply (DI_agree6a ROM mem S p zp ds flush ra sp K FR HA M3 M3 M3' X1 _ HDI3 Hag4 WIN); [| exact HG3].
      pose proof HDI3 as (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & MF3 & _) & _) & _).
      intros x [Hin|[]]. apply MF3. unfold AM_STK in Hin. lia. }
    assert (HAF3' : AF M3').
    { apply (AF_agree _ _ _ _ _ _ _ _ _ _ _ HA _ (ds_strm X1) M3 M3' HAF3 Hag4); [| lia].
      intros x Hx. specialize (WIN x Hx). unfold DeflKit6a.GDo. cbn [in_franges]. left. lia. }
    assert (HFPS3 : FPSA M3' regs).
    { assert (HF0 : FPSA M3 regs) by (subst M3; apply FPSA_write_other; [exact HFPS2 | lia | lia | lia | lia]).
      eapply (FPSA_agree _ M3 M3' regs HF0 Hag4); [| lia | lia].
      intros x Hx [Hin|[]]. cbn in Hin. unfold AM_STK in Hin. lia. }
    assert (FR4 : FPREGSA R4).
    { unfold FPREGSA, FPREGSA0. rewrite !Hfr4 by reflexivity. repeat split; assumption. }
    (* piece D *)
    destruct (fp_dA R4 M3 M3' X1 (Z.of_nat n) HDI3' HAF3' FR4
                ltac:(rewrite (Hfr4 19%bv eq_refl); exact B19)
                ltac:(rewrite (Hfr4 21%bv eq_refl); exact B21) ltac:(rewrite (Hfr4 25%bv eq_refl); exact B25)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (R5 & Hms5 & FR5 & Hfr5).
    (* the final memory: fp_finish's tower over memcpy's write, carried across the window and reordered *)
    pose proof (fp_finish _ _ _ _ _ _ _ _ _ _ _ HH m1 M2 X1 n (cs_total_out (ds_strm X1) + Z.of_nat n) HDI2
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(reflexivity)) as HD6.
    cbv zeta in HD6.
    set (TU := fun B : word -> option byte =>
      wbytes (wbytes (wbytes (wbytes (wbytes B (zw (strm + 24)) (Z_to_le_bytes 8 (OUTB + olen + Z.of_nat n)))
                (zw (strm + 32)) (Z_to_le_bytes 4 (cs_avail_out (ds_strm X1) - Z.of_nat n)))
                (zw (strm + 40)) (Z_to_le_bytes 8 (cs_total_out (ds_strm X1) + Z.of_nat n)))
                (zw (S + 32)) (Z_to_le_bytes 8 (PB + ds_pending_out X1 + Z.of_nat n)))
                (zw (S + 40)) (Z_to_le_bytes 8 (ds_pending X1 - Z.of_nat n))).
    set (TC := fun B : word -> option byte =>
      if ds_pending X1 - Z.of_nat n =? 0 then wbytes B (zw (S + 32)) (Z_to_le_bytes 8 PB) else B).
    assert (HD6' : DI m1 (TC (TU M3)) (fp_tail X1 (Z.of_nat n))) by exact HD6.
    assert (AGU : agree_out [(SP - 96 - AM_STK, AM_STK)] (TC (TU M3)) (TC (TU M3'))).
    { unfold TC, TU. destruct (_ =? 0); repeat apply agree_out_wbytes2; exact Hag4. }
    assert (GRU : forall x, TC (TU M3) x <> None -> TC (TU M3') x <> None).
    { unfold TC, TU. destruct (_ =? 0); repeat apply grows_wbytes2; exact HG3. }
    assert (MFU : forall x : word, in_franges [(SP - 96 - AM_STK, AM_STK)] (bv_unsigned x) -> TC (TU M3) x <> None).
    { pose proof HD6' as (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & MFu & _) & _) & _).
      intros x [Hin|[]]. apply MFu. unfold AM_STK in Hin. lia. }
    pose proof (DI_agree6a ROM mem S p zp ds flush ra sp K FR HA m1 _ _ _ _ HD6' AGU WIN MFU GRU) as HDu.
    assert (EQT : forall x, fp_towerA M3' X1 (Z.of_nat n) x = TC (TU M3') x).
    { intros x. unfold fp_towerA, TC, TU. cbv zeta. fold olen.
      destruct (_ =? 0).
      - apply wbytes_local. apply wbytes_local. apply wbytes_perm3; rewrite ?length_Z_to_le_bytes; cbn; lia.
      - apply wbytes_local. apply wbytes_perm3; rewrite ?length_Z_to_le_bytes; cbn; lia. }
    pose proof (DI_ext6a m1 _ _ _ HDu EQT) as HDI5.
    assert (AGT : agree_out [(strm, 112); (S, 5968)] M3' (fp_towerA M3' X1 (Z.of_nat n))).
    { unfold fp_towerA. cbv zeta. destruct (_ =? 0);
        repeat (apply agree_out_wbytes;
                [ | rewrite ?length_Z_to_le_bytes; cbn; lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                  | rewrite ?length_Z_to_le_bytes; cbn;
                    first [ apply sub_franges_here; lia | apply sub_franges_later; apply sub_franges_here; lia ] ]);
        apply agree_out_refl. }
    assert (HAF5 : AF (fp_towerA M3' X1 (Z.of_nat n))).
    { pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & AS1 & _ & _ & _ & _ & AS6 & _).
      unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE, zsl_SIZE in AS1, AS6.
      apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA _ M3' _ HAF3' AGT).
      - intros x [Hx|[Hx|[]]]; unfold SHB, HIGHMEM_LO; lia.
      - intros x Hx Hi. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi]. unfold ZRF. cbn [in_franges].
        destruct Hx as [Hx|[Hx|[]]]; [do 6 right; left | right; left]; unfold ds6_SIZE, zsl_SIZE; lia. }
    assert (HFPS5 : FPSA (fp_towerA M3' X1 (Z.of_nat n)) regs).
    { eapply (FPSA_agree _ M3' _ regs HFPS3 AGT); [| lia | lia].
      intros x Hx [Hin|[Hin|[]]]; lia. }
    pose proof FR5 as ((H8' & H20' & H22' & H2') & _).
    (* piece E *)
    destruct (fp_eA R5 regs _ r HFPS5 H2' P1 Hret ltac:(lia) ltac:(lia) ltac:(lia))
      as (R6 & Hms6 & D2 & D1 & D8 & D9 & D18 & D19 & D20 & D21 & D22 & D23 & D24 & D25 & Hfr6).
    exists R6, (fp_towerA M3' X1 (Z.of_nat n)). split.
    { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3|].
      eapply mstepsF_trans; [exact Hms4|]. eapply mstepsF_trans; [exact Hms5 | exact Hms6]. }
    split; [exact HDI5|]. split; [exact HAF5|]. split; [exact D2|]. split; [exact D1|].
    unfold FP_CLOB6a. reg_frame.
Qed.

End Walk.
End FXG.
