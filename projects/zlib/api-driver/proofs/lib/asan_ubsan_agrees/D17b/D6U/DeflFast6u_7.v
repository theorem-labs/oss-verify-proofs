(*         (Part D, unit E, E3 route (iii),           ): deflate_fast on the dsl image (D6U), the composition.
   The loop by fuel induction against deflate_fast_loop (DeflFast6u_6.trip per iteration), the tail against
   deflate_tail (tail_st ..), and the top theorem [deflate_fast_run6u_ok]: the lz contract at frame DFAST_FRAME6u
   under [fast_safe6u]. Same structure as DeflSlow6u_9 / DeflHuff6u_3. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free DeflSlow6_3_free DeflSlow6_4_free DeflSlow6_5_free DeflSlow6_5b_free DeflSlow6_6_free DeflSlow6_7_free DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u DS6u Callee6u TreesRod6u TreesApi6u TrApi6u
  Lmatch6u_run FillWin6uA FillWin6uD DeflBlkApi6u DeflKit6u FlushPend6u DeflCall6u
  DeflFast6u_M DeflFast6u_S DeflFast6u_1 DeflFast6u_4 DeflFast6u_5 DeflFast6u_6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require DeflSlow6_11p.   (* fill_wrap: fill_window keeps wrap (image free) *)
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* the tail's model cases *)
Lemma ftl_fin : forall s fl, fl = Z_FINISH ->
  deflate_tail s fl = (fst (flush_block s 1),
                       match snd (flush_block s 1) with
                       | Some bs => if negb (ds_pending (fst (flush_block s 1)) =? 0) || negb (ds_wrap (fst (flush_block s 1)) =? 0)
                                    then bs else finish_done
                       | None => finish_done end).
(* zlib 1.4 (                 ): p5's DeflateBlk.deflate_tail (STATEMENT CHANGE, as D6U/DeflHuff6u_3.htail_fin) *)
Proof.
  intros s fl ->. unfold deflate_tail. cbn [Z.eqb Z_FINISH Pos.eqb].
  destruct (flush_block s 1) as [s' [bs|]]; cbn [fst snd]; [destruct (negb _ || negb _)|]; reflexivity.
Qed.

(* the wrapper at the loop's break, for the 1.4 tail block (                 ; as D6U/DeflHuff6u_3.hbrk_wrap): the
   break comes out of the fill, where fstep_ok gives rb_wrap, and fill_window keeps wrap *)
Lemma st_bflush_nb : forall s b, snd (DeflSlow6_M_free.st_bflush s b) <> LBreak.
Proof.
  intros s [|]; unfold DeflSlow6_M_free.st_bflush; [destruct (flush_block s 0) as [s' [bs|]]|]; cbn [snd]; discriminate.
Qed.
Lemma f_rest_nb : forall s, snd (f_rest s) <> LBreak.
Proof. intros s. unfold f_rest. cbv zeta. apply st_bflush_nb. Qed.
Lemma fbrk_wrap : forall FBSAFE ws hs X fl, fstep_ok FBSAFE ws hs X fl -> snd (f_body X fl) = LBreak ->
  0 <= ds_wrap (fst (f_body X fl)) < 2 ^ 31.
Proof.
  intros FBSAFE ws hs X fl (Hlk0 & Hfw & _) H. unfold f_body in H |- *.
  destruct (Z_lt_le_dec (ds_lookahead X) 262) as [LO|HI].
  - rewrite (DeflSlow6_M_free.st_fill_lo X fl LO) in H |- *. cbn [fst snd] in H |- *. revert H.
    destruct (DeflSlow6_M_free.fill_out (fill_window X) fl) as [o|]; cbn [fst snd]; intros H.
    + rewrite DeflSlow6_11p.fill_wrap.
      destruct (RbWrap6u.rb_wrap_cases _ (proj1 (proj2 (Hfw LO)))) as [W|[W|W]]; rewrite W; lia.
    + exfalso. exact (f_rest_nb _ H).
  - rewrite (DeflSlow6_M_free.st_fill_hi X fl HI) in H. cbn [fst snd] in H. exfalso. exact (f_rest_nb _ H).
Qed.

Lemma ftl_none : forall s fl, fl <> Z_FINISH -> ds_sym_next s = 0 ->
  deflate_tail s fl = (s, block_done).
Proof.
  intros s fl Hf Hs. unfold deflate_tail. destruct (Z.eqb_spec fl Z_FINISH); [lia|].
  rewrite Hs. reflexivity.
Qed.

Lemma ftl_fbt : forall s fl, fl <> Z_FINISH -> ds_sym_next s <> 0 ->
  deflate_tail s fl = (fst (flush_block s 0), match snd (flush_block s 0) with Some bs => bs | None => block_done end).
Proof.
  intros s fl Hf Hs. unfold deflate_tail. destruct (Z.eqb_spec fl Z_FINISH); [lia|].
  destruct (Z.eqb_spec (ds_sym_next s) 0); [lia|]. cbn [negb].
  destruct (flush_block s 0) as [s' [bs|]]; reflexivity.
Qed.

Lemma fcode_fin : forall (R : bvmap 5 word) (o : option block_state),
  getr R 10 = zw (match o with Some bs => bs_code bs | None => 3 end) ->
  getr R 10 = zw (bs_code (match o with Some bs => bs | None => finish_done end)).
Proof. intros R [bs|] H; exact H. Qed.
Lemma fcode_blk : forall (R : bvmap 5 word) (o : option block_state),
  getr R 10 = zw (match o with Some bs => bs_code bs | None => 1 end) ->
  getr R 10 = zw (bs_code (match o with Some bs => bs | None => block_done end)).
Proof. intros R [bs|] H; exact H. Qed.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp : Z).
Local Abbreviation W := (p_window p).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation lbs := (ds_lit_bufsize ds).
Local Abbreviation SP := (sp - 112).
Hypothesis HH : DKH ROM mem S p zp ds flush ra sp DFAST_FRAME6u DFAST_FR6u.
Hypothesis MEMCPY : memcpy_run6u.
Hypothesis MEMSET : memset_run6u.
Hypothesis ADLER : adler32_run6u ROM.
Hypothesis TFBITS : tr_flush_bits_run6u.
Variable FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop.
Hypothesis TFB : tr_flush_block_run6u FBSAFE.
Local Abbreviation DI := (DeflKit6u.DI ROM mem S p zp ds sp DFAST_FRAME6u DFAST_FR6u).

Let HL : ZRH6u DFAST_FRAME6u mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Local Abbreviation HREGS := (DeflFast6u_1.HREGS S flush sp).
Local Abbreviation KEEP := DeflFast6u_6.KEEP.
Local Abbreviation KEEP_via := DeflFast6u_6.KEEP_via.
Local Abbreviation EXITS := (DeflFast6u_6.EXITS S flush sp).
Local Abbreviation trip := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_6.trip ROM mem S p zp ds flush ra sp HH MEMCPY MEMSET ADLER TFBITS FBSAFE TFB).
Local Abbreviation from_fbt := (DeflFast6u_6.from_fbt ROM mem S p zp ds flush ra sp HH MEMCPY MEMSET TFBITS FBSAFE TFB).
Local Abbreviation from_fin := (DeflFast6u_6.from_fin ROM mem S p zp ds flush ra sp HH MEMCPY MEMSET TFBITS FBSAFE TFB).
Local Abbreviation brk_blk := (DeflFast6u_5.brk_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation ret1_blk := (DeflFast6u_4.ret1_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation FRM := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_5.FRM sp).
Local Abbreviation FRM_keep := (DeflFast6u_5.FRM_keep ROM mem S p zp ds flush ra sp HH).
Local Abbreviation pro_blk := (DeflFast6u_5.pro_blk ROM mem S p zp ds flush ra sp HH).
Local Abbreviation epi_blk := (DeflFast6u_5.epi_blk ROM mem S p zp ds flush ra sp HH).

Local Ltac keep_via HK Hfr := apply (KEEP_via _ _ _ _ HK Hfr); reflexivity.

(* ------------------------------------------------------------------ *)
(* The loop, by fuel                                                   *)
(* ------------------------------------------------------------------ *)

Definition LEXIT (regs : bvmap 5 word) (pc : word) (m : word -> option byte)
           (R : bvmap 5 word) (M : word -> option byte) (r : deflate_state * option block_state) : Prop :=
  match snd r with
  | None => HREGS R /\ 0 <= ds_wrap (fst r) < 2 ^ 31
            /\ msteps s6u_segs (mkst regs pc m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_fast + 0x5f8)) : word) M s6u_rom)
  | Some bs => getr R 10 = zw (bs_code bs) /\ getr R 2 = zw SP
               /\ msteps s6u_segs (mkst regs pc m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_fast + 0x74c)) : word) M s6u_rom)
  end.

Lemma loop_run : forall n regs0 regs m1 m X,
  DI m1 m X -> HREGS regs -> KEEP regs0 regs -> floop_ok FBSAFE ws hs n X flush ->
  exists R M, DI m1 M (fst (deflate_fast_loop n X flush)) /\ KEEP regs0 R
    /\ LEXIT regs ((waddr! (AddrU.f_deflate_fast + 0x80)) : word) m R M (deflate_fast_loop n X flush).
Proof.
  induction n as [|n IH]; intros regs0 regs m1 m X HDI HRG HK HLO; [destruct HLO|].
  rewrite floop_ok_S in HLO. destruct HLO as [HTO HLO]. rewrite floop_step.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U.DeflFast6u_7.FXG.Walk.trip regs0 regs m1 m X HDI HRG HK HTO) as (R1 & M1 & HDI1 & HK1 & HX1).
  (* 1.4 (      ): the break's wrapper range goes to the tail (LEXIT's new conjunct; STATEMENT CHANGE) *)
  pose proof (fbrk_wrap _ _ _ _ _ HTO) as Hbw.
  unfold DeflFast6u_6.EXITS in HX1. revert HLO HDI1 HX1 Hbw. generalize (fst (f_body X flush)). intros X' HLO HDI1 HX1 Hbw.
  destruct (snd (f_body X flush)) as [| |bs].
  - destruct HX1 as (HRG1 & Hms1).
    destruct (IH regs0 R1 m1 M1 X' HDI1 HRG1 HK1 HLO) as (R & M & HDI' & HK' & HX').
    exists R, M. split; [exact HDI'|]. split; [exact HK'|].
    unfold LEXIT in *. destruct (snd (deflate_fast_loop n X' flush)) as [bs|].
    + destruct HX' as (A & B & C). split; [exact A|]. split; [exact B|]. eapply msteps_trans; [exact Hms1 | exact C].
    + destruct HX' as (A & W & C). split; [exact A|]. split; [exact W|]. eapply msteps_trans; [exact Hms1 | exact C].
  - exists R1, M1. split; [exact HDI1|]. split; [exact HK1|]. unfold LEXIT. cbn [fst snd].
    destruct HX1 as (A & C). split; [exact A|]. split; [exact (Hbw eq_refl) | exact C].
  - exists R1, M1. split; [exact HDI1|]. split; [exact HK1|]. exact HX1.
Qed.

(* ------------------------------------------------------------------ *)
(* The tail: insert := min(strstart, 2), then the last flush            *)
(* ------------------------------------------------------------------ *)

Lemma tail_run : forall regs0 regs m1 m X,
  DI m1 m X -> HREGS regs -> KEEP regs0 regs -> 0 <= ds_wrap X < 2 ^ 31 -> ftail_ok FBSAFE X flush ->
  exists R M, DI m1 M (fst (deflate_tail (tail_st X) flush)) /\ KEEP regs0 R
    /\ msteps s6u_segs (mkst regs ((waddr! (AddrU.f_deflate_fast + 0x5f8)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_fast + 0x74c)) : word) M s6u_rom)
    /\ getr R 10 = zw (bs_code (snd (deflate_tail (tail_st X) flush))) /\ getr R 2 = zw SP.
Proof.
  intros regs0 regs m1 m X HDI HRG HK HWX (Hstr & Hbs & Hsn & HFIN & HFBT).
  destruct (brk_blk regs m1 m X HDI HRG Hstr Hbs Hsn) as (R1 & M1 & Hms1 & HDI1 & HRG1 & Hfin & Hnf & A2 & Hfr1).
  assert (HK1 : KEEP regs0 R1) by (keep_via HK Hfr1).
  unfold DeflFast6u_5.brk_pc in Hms1.
  revert Hms1. destruct (Z.eqb_spec flush 4) as [F4|F4]; intros Hms1.
  - rewrite (ftl_fin (tail_st X) flush F4).
    destruct (Hfin F4) as (A10 & A11 & A12 & A13 & A1).
    destruct (from_fbt regs0 R1 m1 M1 (tail_st X) HDI1 HRG1 HK1 A10 A11 A12 A13 A1 HWX (HFIN F4))
      as (R & M & HDI' & HK' & Hms' & B10 & B2).
    revert HDI' B10. generalize (flush_block (tail_st X) 1). intros [X9 o] HDI' B10. cbn [fst snd] in HDI', B10 |- *.
    exists R, M. split; [exact HDI'|]. split; [exact HK'|]. split; [eapply msteps_trans; [exact Hms1 | exact Hms']|].
    split; [| exact B2].
    destruct o as [bs|]; [revert B10; destruct (negb _ || negb _); intros B10|]; exact B10.
  - revert Hms1. destruct (Z.eqb_spec (ds_sym_next X) 0) as [N0|N0]; intros Hms1.
    + rewrite (ftl_none (tail_st X) flush F4 N0). cbn [fst snd bs_code].
      destruct (ret1_blk R1 M1 HRG1) as (R4 & Hms4 & HRG4 & Z1 & Hfr4).
      exists R4, M1. split; [exact HDI1|]. split; [keep_via HK1 Hfr4|].
      split; [eapply msteps_trans; [exact Hms1 | exact Hms4]|].
      split; [exact Z1 | destruct HRG4 as (_ & W2 & _); exact W2].
    + rewrite (ftl_fbt (tail_st X) flush F4 N0).
      destruct (Hnf F4 N0) as (A10 & A11 & A12 & A13 & A1).
      destruct (from_fin regs0 R1 m1 M1 (tail_st X) HDI1 HRG1 HK1 A10 A11 A12 A13 A1 (HFBT F4 N0))
        as (R & M & HDI' & HK' & Hms' & B10 & B2).
      revert HDI' B10. generalize (flush_block (tail_st X) 0). intros [X9 o] HDI' B10. cbn [fst snd] in HDI', B10 |- *.
      exists R, M. split; [exact HDI'|]. split; [exact HK'|].
      split; [eapply msteps_trans; [exact Hms1 | exact Hms']|].
      split; [exact (fcode_blk _ _ B10) | exact B2].
Qed.

(* ------------------------------------------------------------------ *)
(* The whole function                                                  *)
(* ------------------------------------------------------------------ *)

Lemma DI_fin : forall m1 m X, DI m1 m X -> agree_out [(sp - 112, 112)] mem m1 ->
  ZR6u m S p zp X /\ agree_out (ZRFo DFAST_FRAME6u S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm X))))) mem m /\ rod6u m /\ ROM m
  /\ (forall x, mem x <> None -> m x <> None)
  /\ lzk ds X.
Proof.
  intros m1 m X (HB & HR & HS3) Hag1.
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  assert (HagO : agree_out (ZRFo DFAST_FRAME6u S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm X))))) mem m).
  { eapply agree_out_trans.
    - eapply agree_out_weaken; [exact Hag1|]. unfold ZRFo, DFAST_FRAME6u. cbn [in_franges]. intros x Hx. lia.
    - eapply agree_out_weaken; [exact HAG|]. unfold DeflKit6u.GDo, ZRFo, DFAST_FRAME6u, DFAST_FR6u, ds6_SIZE, zsl_SIZE. cbn [in_franges]. intros x Hx. lia. }
  split; [| split; [exact HagO | split; [exact HRC | split; [exact HRD | split; [exact HGR0|]]]]].
  - unfold ZR6u, ds6u_windowA, ds6u_prevA, ds6u_headA, ds6u_arrays. repeat (split; [assumption|]). exact Zo.
  - destruct HS3 as (E1 & E2 & E3). destruct HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
    pose proof HB as (_ & _ & _ & _ & Epbl & _). unfold lzk.
    repeat (split; [first [assumption | lia]|]). exact Hol.
Qed.

Lemma bvneq' : forall (r k : reg) (z : Z), (bv_unsigned r =? bv_unsigned k) = false -> bv_unsigned k = z -> bv_unsigned r <> z.
Proof. intros r k z H <-. apply Z.eqb_neq. exact H. Qed.

Local Ltac bvlits :=
  repeat match goal with H : (_ || _)%bool = false |- _ => apply Bool.orb_false_elim in H; destruct H end;
  repeat match goal with H : (bv_unsigned ?r =? bv_unsigned ?k) = false |- _ =>
    let z := eval vm_compute in (bv_unsigned k) in pose proof (bvneq' r k z H eq_refl); clear H end.

Lemma reg_frame_fin : forall (R4 R3 regs : bvmap 5 word),
  getr R4 2 = getr regs 2 ->
  (forall r : reg, reg_in r [1; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = true -> getr R4 r = getr regs r) ->
  (forall r : reg, reg_in r [1; 2; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = false -> getr R4 r = getr R3 r) ->
  KEEP regs R3 ->
  forall r : reg, reg_in r LZ_CLOB = false -> getr R4 r = getr regs r.
Proof.
  intros R4 R3 regs H2 Hrest Hfr [K3 K4] r Hr.
  pose proof (u5_range r) as Ur.
  destruct (reg_in r [1; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv) eqn:E1; [exact (Hrest r E1)|].
  destruct (bv_eqb r 2) eqn:E2.
  { assert (Er : r = 2%bv) by (apply bv_eq; unfold bv_eqb in E2; apply Z.eqb_eq in E2; exact E2). subst r. exact H2. }
  assert (E3 : reg_in r [1; 2; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = false).
  { cbn [reg_in] in E1 |- *. rewrite E2. rewrite Bool.orb_false_l. exact E1. }
  rewrite (Hfr r E3).
  destruct (bv_eqb r 0) eqn:E0.
  { assert (Er : r = 0%bv) by (apply bv_eq; unfold bv_eqb in E0; apply Z.eqb_eq in E0; exact E0). subst r. reflexivity. }
  destruct (bv_eqb r 3) eqn:E3'.
  { assert (Er : r = 3%bv) by (apply bv_eq; unfold bv_eqb in E3'; apply Z.eqb_eq in E3'; exact E3'). subst r. exact K3. }
  destruct (bv_eqb r 4) eqn:E4'.
  { assert (Er : r = 4%bv) by (apply bv_eq; unfold bv_eqb in E4'; apply Z.eqb_eq in E4'; exact E4'). subst r. exact K4. }
  exfalso. unfold LZ_CLOB in Hr. cbn [reg_in] in Hr, E1, E3. unfold bv_eqb in *.
  bvlits. lia.
Qed.

Theorem deflate_fast_run : forall regs,
  fast_safe6u FBSAFE ds flush ->
  getr regs 10 = zw S -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrU.f_deflate_fast) : word) mem s6u_rom) (mkst R ra m' s6u_rom)
    /\ ZR6u m' S p zp (fst (deflate_fast ds flush))
    /\ getr R 10 = zw (bs_code (snd (deflate_fast ds flush)))
    /\ getr R 2 = zw sp
    /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
    /\ agree_out (ZRFo DFAST_FRAME6u S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm (fst (deflate_fast ds flush))))))) mem m'
    /\ rod6u m'
    /\ ROM m'
    /\ (forall x, mem x <> None -> m' x <> None)
    /\ lzk ds (fst (deflate_fast ds flush)).
Proof.
  intros regs (HLO & HTL) P10 P11 P2 P1.
  rewrite deflate_fast_eq.
  revert HLO HTL. generalize (lz_fuel ds). intros n HLO HTL.
  destruct (pro_blk regs P10 P11 P2 P1) as (R0 & M0 & Hms0 & HDI0 & HFRM & HRG0 & Hfr0 & Hag0).
  assert (HK0 : KEEP regs R0) by (apply (KEEP_via regs regs R0 _ (DeflFast6u_6.KEEP_refl regs) Hfr0); reflexivity).
  destruct (loop_run n regs R0 M0 M0 ds HDI0 HRG0 HK0 HLO) as (R3 & M3 & HDI3 & HK3 & HX3).
  unfold LEXIT in HX3.
  revert HTL HDI3 HX3. generalize (fst (deflate_fast_loop n ds flush)). intros XL HTL HDI3 HX3.
  assert (FIN : forall R M X (code : Z),
            DI M0 M X -> KEEP regs R -> getr R 10 = zw code -> getr R 2 = zw SP ->
            msteps s6u_segs (mkst regs ((waddr! AddrU.f_deflate_fast) : word) mem s6u_rom) (mkst R ((waddr! (AddrU.f_deflate_fast + 0x74c)) : word) M s6u_rom) ->
            exists R' m',
              msteps s6u_segs (mkst regs ((waddr! AddrU.f_deflate_fast) : word) mem s6u_rom) (mkst R' ra m' s6u_rom)
              /\ ZR6u m' S p zp X /\ getr R' 10 = zw code /\ getr R' 2 = zw sp
              /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R' r = getr regs r)
              /\ agree_out (ZRFo DFAST_FRAME6u S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm X))))) mem m' /\ rod6u m' /\ ROM m'
              /\ (forall x, mem x <> None -> m' x <> None)
              /\ lzk ds X).
  { intros R M X code HDI HK A10 A2 Hms.
    destruct (epi_blk R regs M0 M X HDI (FRM_keep M0 M X regs HDI HFRM) P1 A2)
      as (R9 & Hms9 & B2 & B10 & Hrest & Hfr9).
    destruct (DI_fin M0 M X HDI Hag0) as (HZ & Hag & Hrc & Hrd & Hgr & Hk).
    exists R9, M. split; [eapply msteps_trans; [exact Hms | exact Hms9]|].
    split; [exact HZ|]. split; [rewrite B10; exact A10|]. split; [exact B2|].
    split; [apply (reg_frame_fin R9 R regs); [rewrite B2, P2; reflexivity | exact Hrest | exact Hfr9 | exact HK]|].
    split; [exact Hag|]. split; [exact Hrc|]. split; [exact Hrd|]. split; [exact Hgr | exact Hk]. }
  destruct (snd (deflate_fast_loop n ds flush)) as [bs|].
  - destruct HX3 as (A10 & A2 & Hms3). cbn [fst snd].
    exact (FIN R3 M3 XL (bs_code bs) HDI3 HK3 A10 A2 ltac:(eapply msteps_trans; [exact Hms0 | exact Hms3])).
  - destruct HX3 as (HRG3 & HW3 & Hms3).
    destruct (tail_run regs R3 M0 M3 XL HDI3 HRG3 HK3 HW3 HTL) as (R4 & M4 & HDI4 & HK4 & Hms4 & A10 & A2).
    exact (FIN R4 M4 _ _ HDI4 HK4 A10 A2 ltac:(eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms3 | exact Hms4])).
Qed.

End Walk.

(* ------------------------------------------------------------------ *)
(* The lz contract                                                     *)
(* ------------------------------------------------------------------ *)

Theorem deflate_fast_run6u_ok :
  forall (ROM : (word -> option byte) -> Prop) (FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop),
    memcpy_run6u -> memset_run6u -> adler32_run6u ROM -> tr_flush_bits_run6u -> tr_flush_block_run6u FBSAFE ->
    rom_local6u ROM ->
    deflate_fast_run6u ROM (fun ds flush => DWF ds /\ fast_safe6u FBSAFE ds flush).
Proof.
  intros ROM FBSAFE MEMCPY MEMSET ADLER TFBITS TFB HRL.
  unfold deflate_fast_run6u, lz_contract6u.
  intros mem S p zp ds flush ra sp regs HL Hret HZR HROM [HWF HSAFE] Hfl P10 P11 P2 P1.
  assert (HKK : 0 <= DFAST_FR6u <= DFAST_FRAME6u) by (unfold DFAST_FRAME6u, DFAST_FR6u; lia).
  destruct (deflate_fast_run ROM mem S p zp ds flush ra sp
              {| dsh_L := HL; dsh_ret := Hret; dsh_zr := HZR; dsh_flush := Hfl; dsh_wf := HWF; dsh_rom := HROM; dsh_roml := HRL;
                 dsh_K := HKK |}
              MEMCPY MEMSET ADLER TFBITS FBSAFE TFB
              regs HSAFE P10 P11 P2 P1)
    as (R & m' & Hms & HZ & A10 & A2 & Hfr & Hag & Hrc & Hrd & Hgr & Hk).
  exists R, m'. unfold A6U_DEFLATE_FAST. replace (zw AddrU.f_deflate_fast) with ((waddr! AddrU.f_deflate_fast) : word) by (apply bv_eq; reflexivity).
  split; [exact Hms|]. split; [exact HZ|]. split; [exact A10|]. split; [exact A2|]. split; [exact Hfr|].
  split; [exact Hag|]. split; [exact Hrc|]. split; [exact Hrd|]. split; [exact Hgr | exact Hk].
Qed.
End FXG.
