(*                       r2 PLAIN ARM 8, THE FIVE OPERAND READERS AND THE EXTRA FLAG, inlined in target_run,                
   11-15 text D17b/DP/Sp/P_dhdrO_rd.v (dh_p0 .. dh_p4, dh_s5;       ) to the r2 pin, symbol plus offset only. Entered with
   the bit reservoir EMPTY (a2 = nbits = 0):  text = flag ; time = u32 ; os = byte ; xflags = byte ; hcrc = flag ; extra? = flag.
   r2 listing (                            ):
     +0x32d4 beqz a2 (taken) ; +0x32ec ld a1,536(sp) ; ld a0,552(sp) ; li a2,7 ; bgeu a1,a0 -> +0x34fc (li a3,0) ;
             else the byte at prog + pc into a3, pc + 1 stored                                          (dh_p0)
     +0x3500 add s1,s0,16 ; and a5,a3,1 ; srlw a4,a3,1 ; sw a4,1096(sp) ; sw a2,1100(sp) ; sw a5,0(s1) ;
             the four time bytes into a5, a6 (<< 8), a7, t0 (<< 8), each 0 past the frame's end        (dh_p1)
     +0x35a0 or a5,a6,a5 ; or a6,t0,a7 ; sll a6,a6,16 ; or a5,a5,a6 ; sd a5,24(s0) ; the os byte into a5 (dh_p2)
     +0x35d4 sw a5,36(s0) ; the xflags byte into a5                                                     (dh_p3)
     +0x35f8 sw a5,32(s0) ; beqz a2 (7: no) ; addw a5,a2,-1 ; and a4,a4,1 ; srlw a2,a3,2 ; sw a2,1096(sp) ;
             sw a5,1100(sp) ; sw a4,84(s0) ; bnez a5 (6: yes) ; +0x366c addw a0,a5,-1 ; and a1,a2,1 ;
             srl a2,a2,1 ; sw a2,1096(sp) ; sw a0,1100(sp) ; beqz a1 -> +0x372c (no extra field)        (dh_p4)
     +0x3684 the extra field (A8M_xtr) ; +0x372c the name flag, a0 = nbits = 5.
   r2 register roles [11-15]: the block A in s0 [s8], the struct A + 16 in s1 [s0]; V at SPF+520 [536].
   RAW MACHINE LEVEL: no model, no invariant, no Section. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Tr2.Pf.A8 Require Import A8_pure A8M_head.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmRep.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_A8M_rd () := KReplay.lz_vm "##uvI4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00I47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees7DslSpec7VmCells3vmc!t5/4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K!tx=N02!sD=8positive!sKI3!ty<6option00C!wA:5!w1$7Prelude5bvmap!tAG1C56Stdlib6ZArith6BinInt1Z2le!um>Z02!s`<3add!sC=pow!tB>t!tB@1C!y'fVATC:!smT4D17b2DP5DPImg5psegs!t\V3Lib3Arr4u8ro!uDf7mv_prog!tY[Mem7mem_invC<!v3\3Tr22Sp7P_aflag6u8_pre!uUf;!uU&_len!|'25Logic2or00!usZ4Step8rw_cellsC=!uuaPf2A86A8M_rd4hdr8!swo3ZC4!svr8C!vn73not!w/9eq00!tQo5dh_fe!sxo6dh_vmc!syshdr!ywZ5Frame5munch!yupdh_W!tbawmono!|F[Exec3evt!sfZ6MState2MS!u:`3mkRC!#=R?7Z_to_bv!y$pP8_XTRK!#=@B2!uRZ8PropExec7seg_rom!u3sNMF!~?83and!#BTg6vmc_wf00!#=};6modul!#;Ef5VSIZE!t7=of_natC!ws<length!tWgmv_pc!sof<mv_frame_end!xjh8A8M_hea!xl$RD!#7ko:obn_bounds!{x<3nat01!wJ<3fst!#:yoobn!t;=snd!twA2!v=pres_flagsO!zb<4land!#4v@8bv_swrap!{O=shiftr!#5eAbv_!sl$!~Bfset!{Vi8set_bit!#B^o8obn_mono!s{o<!#FT$_setp!#?Ko>!t#,bit!|W3!#B]+1!zx<!#R$$2I4!y5&9micromega:ZM!s1';!yJ%!t{$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN!ulC1!sr66VarMap1t03!sD@!sbA!vn7!sD,!v`75Tauto8GFormula08I!v/C7!sQ'0C!su;5eKind!#Wl<uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr!yLF3Op203K!uOA!u/G5!sJF3!v~<8B!sJ&C!zS@CZ!sT$Checker_sou!w[?bool!#[~-!sF81!t@A=!t@0C!zK<4find!wWE1!wWI5!spE7!#Onrp0!#V{d9P_u16_u645obyte!wb=prod!wb?!sF$1!#Kb_B!#VT&_transport!#=R24Znat5Nat2Z9is_nonneg!wBE3!{RF6!sJF1!#I{74True!#YG[!ur%=disjoint_from!sq[Cells:!vb%size!z1t1K!th_4cell!#D[p!td$2!tdf!#fR<3mul!u%t3!#ElAl!yd`<munch_weaken!#]I77and_ind!sC86or_i!#Ij3!#RP,!{n95False00!sz89!sC$!s}<!|R%!#3F`7outside!sk`6sub_fp!sj`;!wE%trans!soawmono!so&!zAs4!tiZ3Arr>u8ro!#7M+!#;kH1!z'9eq_ind".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition P8_J0 : Z := (addr! (AddrP.f_target_run + 0x3500)).      (** after the flag byte *)
Definition P8_TJ : Z := (addr! (AddrP.f_target_run + 0x35a0)).      (** the time word's join *)
Definition P8_J5 : Z := (addr! (AddrP.f_target_run + 0x35d4)).      (** after the os byte *)
Definition P8_J6 : Z := (addr! (AddrP.f_target_run + 0x35f8)).      (** after the xflags byte *)
Definition P8_XTR : Z := (addr! (AddrP.f_target_run + 0x3684)).     (** the extra field *)
Definition P8_NMF : Z := (addr! (AddrP.f_target_run + 0x372c)).     (** the name flag *)

(* ===================================================================== *)
(** ** pure facts (P_dhdrO_rd.v, same names)                             *)
(* ===================================================================== *)
Lemma obyte_lt : forall fe (P : list byte) q, q < fe -> obyte fe P q = (zbyte_at P q, q + 1).
Proof. intros fe P q H. unfold obyte. rewrite (proj2 (Z.ltb_lt _ _) H). reflexivity. Qed.
Lemma obyte_ge : forall fe (P : list byte) q, fe <= q -> obyte fe P q = (0, q).
Proof. intros fe P q H. unfold obyte. rewrite (proj2 (Z.ltb_ge _ _) H). reflexivity. Qed.

(** the chain of operand bytes from a cursor: read number n (from 0) and the cursor after it *)
Fixpoint obn (fe : Z) (P : list byte) (pc : Z) (n : nat) : Z * Z :=
  match n with O => obyte fe P pc | S k => obyte fe P (snd (obn fe P pc k)) end.

Lemma obn_bounds : forall fe P pc n, pc <= fe -> 0 <= fst (obn fe P pc n) < 256 /\ pc <= snd (obn fe P pc n) <= fe.
Proof.
  intros fe P pc n H. induction n as [|n IH]; cbn [obn].
  - exact (obyte_range fe P pc H).
  - destruct IH as [_ IH]. pose proof (obyte_range fe P (snd (obn fe P pc n)) ltac:(lia)) as [R1 R2]. split; [exact R1| lia].
Qed.

Lemma obn_mono : forall fe P pc n, pc <= fe -> snd (obn fe P pc n) <= snd (obn fe P pc (S n)).
Proof.
  intros fe P pc n H. cbn [obn]. destruct (obn_bounds fe P pc n H) as [_ B].
  pose proof (obyte_range fe P (snd (obn fe P pc n)) ltac:(lia)) as [_ R]. lia.
Qed.

Lemma u8_pre_setpc : forall vA w P q, u8_pre vA w P -> mv_pc w <= q <= mv_frame_end w -> u8_pre vA (set_pc w q) P.
Proof.
  intros vA w P q (WF & AL & VP & VB & PL & LE & FE & PP & SEP) Hq.
  pose proof (wf_pc w WF) as R1. pose proof (wf_frame_end w WF) as R2. unfold zu64 in R1, R2.
  split; [destruct WF; split; cbn; try assumption; unfold zu64 in *; lia|]. cbn. repeat split; try assumption; lia.
Qed.
Lemma u8_pre_setbits : forall vA w P b n, u8_pre vA w P -> 0 <= b < 2^32 -> 0 <= n < 2^32 -> u8_pre vA (set_bits w b n) P.
Proof.
  intros vA w P b n (WF & AL & VP & VB & PL & LE & FE & PP & SEP) Hb Hn.
  split; [destruct WF; split; cbn; try assumption; unfold zu32 in *; lia|]. cbn. repeat split; assumption.
Qed.

(** the time word's four-byte join, as the stepper leaves it *)
Lemma time_joinO : forall b1 b2 b3 b4, 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 -> 0 <= b4 < 256 ->
  Z.lor (Z.lor (Z.land (Z.shiftl b2 8) 18446744073709551615) b1)
        (Z.land (Z.shiftl (Z.lor (Z.land (Z.shiftl b4 8) 18446744073709551615) b3) 16) 18446744073709551615)
  = b1 + 256 * b2 + 65536 * (b3 + 256 * b4).
Proof.
  intros b1 b2 b3 b4 H1 H2 H3 H4.
  assert (M : forall x, 0 <= x < 2^64 -> Z.land x 18446744073709551615 = x).
  { intros x Hx. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. exact Hx. }
  rewrite !Z.shiftl_mul_pow2 by lia.
  rewrite (M (b2 * 2^8)) by lia. rewrite (M (b4 * 2^8)) by lia.
  rewrite (lor_pow2 8 b1 b2) by lia. rewrite (lor_pow2 8 b3 b4) by lia.
  rewrite (M ((b3 + b4 * 2^8) * 2^16)) by lia.
  rewrite Z.lor_comm. rewrite (lor_pow2 16 (b1 + b2 * 2^8) (b3 + b4 * 2^8)) by lia. lia.
Qed.

(** the three flags of one reservoir byte, as the stepper leaves them *)
Lemma res_flagsO : forall b, 0 <= b < 256 ->
  Z.land (Z.land (bv_swrap 32 (Z.shiftr (bv_wrap 32 b) 1)) 18446744073709551615) 1 = Z.land (Z.shiftr b 1) 1
  /\ Z.land (Z.land (bv_swrap 32 (Z.shiftr (bv_wrap 32 b) 2)) 18446744073709551615) 1 = Z.land (Z.shiftr b 2) 1
  /\ Z.shiftr (Z.land (bv_swrap 32 (Z.shiftr (bv_wrap 32 b) 2)) 18446744073709551615) 1 = Z.shiftr b 3
  /\ bv_swrap 32 (Z.shiftr (bv_wrap 32 b) 1) = Z.shiftr b 1
  /\ 0 <= Z.land (Z.shiftr b 2) 1 <= 1 /\ 0 <= Z.shiftr b 1 < 256 /\ 0 <= Z.shiftr b 3 < 256.
Proof.
  intros b Hb.
  pose proof (byte_cases
    (fun c => ((((((Z.land (Z.land (bv_swrap 32 (Z.shiftr (bv_wrap 32 c) 1)) 18446744073709551615) 1 =? Z.land (Z.shiftr c 1) 1)
                && (Z.land (Z.land (bv_swrap 32 (Z.shiftr (bv_wrap 32 c) 2)) 18446744073709551615) 1 =? Z.land (Z.shiftr c 2) 1))
                && (Z.shiftr (Z.land (bv_swrap 32 (Z.shiftr (bv_wrap 32 c) 2)) 18446744073709551615) 1 =? Z.shiftr c 3))
                && (bv_swrap 32 (Z.shiftr (bv_wrap 32 c) 1) =? Z.shiftr c 1))
                && ((0 <=? Z.land (Z.shiftr c 2) 1) && (Z.land (Z.shiftr c 2) 1 <=? 1)))
                && ((0 <=? Z.shiftr c 1) && (Z.shiftr c 1 <? 256)))
                && ((0 <=? Z.shiftr c 3) && (Z.shiftr c 3 <? 256)))%bool
    ltac:(vm_compute; reflexivity) b Hb) as E.
  apply andb_prop in E. destruct E as [E E7]. apply andb_prop in E. destruct E as [E E6]. apply andb_prop in E. destruct E as [E E5].
  apply andb_prop in E. destruct E as [E E4]. apply andb_prop in E. destruct E as [E E3]. apply andb_prop in E. destruct E as [E1 E2].
  apply andb_prop in E5. destruct E5 as [E5a E5b]. apply andb_prop in E6. destruct E6 as [E6a E6b]. apply andb_prop in E7. destruct E7 as [E7a E7b].
  apply Z.eqb_eq in E1, E2, E3, E4. apply Z.leb_le in E5a, E5b, E6a, E7a. apply Z.ltb_lt in E6b, E7b.
  repeat split; assumption.
Qed.

(** the struct's 80 payload bytes as the cells the arm's stores meet: text ; pad ; time ; xflags ; os ; the 44 bytes
    of the three buffers' fields ; hcrc ; done and pad *)
Definition ZC4 : cell := CB 4 (repeat (Z_to_bv 8 0) 4).
Definition ZC8 : cell := CB 8 (repeat (Z_to_bv 8 0) 8).
Definition hdr8 (ctext ctime cxf cos chcrc : cell) : list cell :=
  [ctext; CB 4 (repeat (Z_to_bv 8 0) 4); ctime; cxf; cos; CB 44 (repeat (Z_to_bv 8 0) 44); chcrc; CB 8 (repeat (Z_to_bv 8 0) 8)].
(** the readers' footprint: V's cursor word, V's two reservoir words, the struct *)
Definition dh_W (SP A : Z) : list (Z * Z) :=
  [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584); (A + 16, A + 96)].

(** a branch whose side lia decides *)
Local Ltac auto_br := let B := fresh "B" in first [br_t B; clear B | br_f B; clear B].
(** step until the pc is [p], or a branch lia does not decide *)
Local Ltac run_until p :=
  repeat (tryif (lazymatch goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?q) _ _ _ _) => constr_eq q p end) then fail else first [auto_br | zstep]).
(** one operand byte at cursor [q]: ld prog ; add ; add pc ; sd pc ; lbu *)
Local Ltac rd_byte w P q b NB PB RD :=
  zstep; zstep; zstep; zstep;
  pose proof (u8ro_read psegs _ (mv_prog w) P q b (wa (mv_prog w + q)) PB NB ltac:(lia) eq_refl) as RD;
  zstep.

(* ===================================================================== *)
(** ** p0: the flag byte                                                *)
(* ===================================================================== *)
Lemma dh_p0 : forall (Q : machine_state -> Prop) (SP : Z) (w : vmc) (P : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 ->
  VAT psegs m (SP + 520) w -> u8ro psegs m (mv_prog w) P -> mem_inv psegs m -> u8_pre (SP + 520) w P -> mv_prog w + mv_prog_len w <= SP ->
  (forall (m' : word -> option byte),
     VAT psegs m' (SP + 520) (set_pc w (snd (obyte (mv_frame_end w) P (mv_pc w)))) ->
     u8ro psegs m' (mv_prog w) P -> mem_inv psegs m' ->
     munch [(SP + 520 + 16, SP + 520 + 24)] m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (mv_frame_end w))
                      (Z_to_bv 64 (snd (obyte (mv_frame_end w) P (mv_pc w)))) (Z_to_bv 64 7)
                      (Z_to_bv 64 (fst (obyte (mv_frame_end w) P (mv_pc w)))) x14 x15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P8_J0) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 x8 x9 x10 x11 (Z_to_bv 64 0) x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P8_RD0) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V PB MI PRE PLO K.
  unfold P8_RD0, P8_J0 in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc w WF) as R1. pose proof (wf_frame_end w WF) as R2. pose proof (wf_prog w WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(SP + 520 + 16, SP + 520 + 24)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  vat_open V.
  (* beqz a2 (taken) ; ld a1,536(sp) ; ld a0,552(sp) ; li a2,7 ; bgeu a1,a0 *)
  zstep. auto_br. zstep. zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_pc w) (mv_frame_end w)) as [LT|GE].
  - rewrite (obyte_lt _ P _ LT) in K. cbn [fst snd] in K. auto_br.
    destruct (nth_error_in P (mv_pc w) ltac:(lia) ltac:(lia)) as (b & NB & ZB). rewrite ZB in K.
    rd_byte w P (mv_pc w) b NB PB RD.
    zstep.   (* j +0x3500 *)
    eapply K; [vat_close; eassumption| exact PB| eassumption| exact MU| exact WM].
  - rewrite (obyte_ge _ P _ GE) in K. cbn [fst snd] in K. auto_br.
    zstep.   (* li a3,0 *)
    eapply K; [vat_close; eassumption| exact PB| eassumption| exact MU| exact WM].
Qed.

(* ===================================================================== *)
(** ** p1: the text flag's stores, then the four time bytes             *)
(* ===================================================================== *)
Local Ltac p1_fin b0 B0R E1 V HDR PB MU WM K :=
  rewrite (unsigned_lit8 b0 B0R) in V, HDR |- *; rewrite E1 in V;
  eapply K; [vat_close; eassumption| exact HDR| exact PB| eassumption| exact MU| exact WM].

Lemma dh_p1 : forall (Q : machine_state -> Prop) (SP A : Z) (w : vmc) (P : list byte) (b0 : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 < A -> A + 96 <= SP -> 0 <= b0 < 256 ->
  VAT psegs m (SP + 520) w -> u8ro psegs m (mv_prog w) P -> mem_inv psegs m -> u8_pre (SP + 520) w P -> mv_prog w + mv_prog_len w <= SP ->
  (A + 96 <= mv_prog w \/ mv_prog w + mv_prog_len w <= A) ->
  rw_cells psegs m (A + 16) (hdr8 ZC4 ZC8 ZC4 ZC4 ZC4) ->
  (forall (m' : word -> option byte),
     VAT psegs m' (SP + 520) (set_bits (set_pc w (snd (obn (mv_frame_end w) P (mv_pc w) 3))) (Z.shiftr b0 1) 7) ->
     rw_cells psegs m' (A + 16) (hdr8 (C4 (Z_to_bv 64 (Z.land b0 1))) ZC8 ZC4 ZC4 ZC4) ->
     u8ro psegs m' (mv_prog w) P -> mem_inv psegs m' -> munch (dh_W SP A) m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 (Z_to_bv 64 (Z.shiftl (fst (obn (mv_frame_end w) P (mv_pc w) 3)) 8)) x6 x7
                      (Z_to_bv 64 A) (Z_to_bv 64 (A + 16)) (Z_to_bv 64 (mv_frame_end w)) (Z_to_bv 64 (snd (obn (mv_frame_end w) P (mv_pc w) 3)))
                      (Z_to_bv 64 7) (Z_to_bv 64 b0) (Z_to_bv 64 (bv_swrap 32 (Z.shiftr (bv_wrap 32 b0) 1)))
                      (Z_to_bv 64 (fst (obn (mv_frame_end w) P (mv_pc w) 0)))
                      (Z_to_bv 64 (Z.shiftl (fst (obn (mv_frame_end w) P (mv_pc w) 1)) 8))
                      (Z_to_bv 64 (fst (obn (mv_frame_end w) P (mv_pc w) 2)))
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P8_TJ) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 A) x9 (Z_to_bv 64 (mv_frame_end w)) (Z_to_bv 64 (mv_pc w)) (Z_to_bv 64 7)
                   (Z_to_bv 64 b0) x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P8_J0) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB A0 ASP B0R V PB MI PRE PLO PSEP HDR K.
  unfold P8_J0, P8_TJ, hdr8, ZC4, ZC8, dh_W in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc w WF) as R1. pose proof (wf_frame_end w WF) as R2. pose proof (wf_prog w WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584); (A + 16, A + 96)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  destruct (res_flagsO b0 B0R) as (_ & _ & _ & E1 & _).
  cbn [obn] in K.
  rewrite <- (unsigned_lit8 b0 B0R).
  vat_open V.
  (* add s1,s0,16 ; and a5,a3,1 ; srlw a4,a3,1 ; sw a4,1096(sp) ; sw a2,1100(sp) ; sw a5,0(s1) ; bgeu a1,a0 *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  destruct (Z.ltb_spec (mv_pc w) (mv_frame_end w)) as [LT1|GE1].
  2: { (* no time byte *)
    repeat (rewrite (obyte_ge _ P _ GE1) in K; cbn [fst snd] in K). change (Z.shiftl 0 8) with 0 in K.
    auto_br. let p := eval cbv in P8_TJ in run_until p.
    p1_fin b0 B0R E1 V HDR PB MU WM K. }
  rewrite (obyte_lt _ P _ LT1) in K. cbn [fst snd] in K. auto_br.
  destruct (nth_error_in P (mv_pc w) ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1). rewrite ZB1 in K.
  rd_byte w P (mv_pc w) b1 NB1 PB RD1.
  zstep.   (* bltu a1,a0 *)
  destruct (Z.ltb_spec (mv_pc w + 1) (mv_frame_end w)) as [LT2|GE2].
  2: { (* one time byte *)
    repeat (rewrite (obyte_ge _ P _ GE2) in K; cbn [fst snd] in K). change (Z.shiftl 0 8) with 0 in K.
    auto_br. let p := eval cbv in P8_TJ in run_until p.
    p1_fin b0 B0R E1 V HDR PB MU WM K. }
  rewrite (obyte_lt _ P _ LT2) in K. cbn [fst snd] in K. replace (mv_pc w + 1 + 1) with (mv_pc w + 2) in K by lia. auto_br.
  destruct (nth_error_in P (mv_pc w + 1) ltac:(lia) ltac:(lia)) as (b2 & NB2 & ZB2). rewrite ZB2 in K.
  rd_byte w P (mv_pc w + 1) b2 NB2 PB RD2.
  zstep. zstep.   (* sll a6,a6,8 ; bgeu a1,a0 *)
  destruct (Z.ltb_spec (mv_pc w + 2) (mv_frame_end w)) as [LT3|GE3].
  2: { (* two time bytes *)
    repeat (rewrite (obyte_ge _ P _ GE3) in K; cbn [fst snd] in K). change (Z.shiftl 0 8) with 0 in K.
    auto_br. let p := eval cbv in P8_TJ in run_until p.
    p1_fin b0 B0R E1 V HDR PB MU WM K. }
  rewrite (obyte_lt _ P _ LT3) in K. cbn [fst snd] in K. replace (mv_pc w + 2 + 1) with (mv_pc w + 3) in K by lia. auto_br.
  destruct (nth_error_in P (mv_pc w + 2) ltac:(lia) ltac:(lia)) as (b3 & NB3 & ZB3). rewrite ZB3 in K.
  rd_byte w P (mv_pc w + 2) b3 NB3 PB RD3.
  zstep.   (* bgeu a1,a0 *)
  destruct (Z.ltb_spec (mv_pc w + 3) (mv_frame_end w)) as [LT4|GE4].
  2: { (* three time bytes *)
    repeat (rewrite (obyte_ge _ P _ GE4) in K; cbn [fst snd] in K). change (Z.shiftl 0 8) with 0 in K.
    auto_br. let p := eval cbv in P8_TJ in run_until p.
    p1_fin b0 B0R E1 V HDR PB MU WM K. }
  rewrite (obyte_lt _ P _ LT4) in K. cbn [fst snd] in K. replace (mv_pc w + 3 + 1) with (mv_pc w + 4) in K by lia. auto_br.
  destruct (nth_error_in P (mv_pc w + 3) ltac:(lia) ltac:(lia)) as (b4 & NB4 & ZB4). rewrite ZB4 in K.
  rd_byte w P (mv_pc w + 3) b4 NB4 PB RD4.
  zstep.   (* sll t0,t0,8 *)
  p1_fin b0 B0R E1 V HDR PB MU WM K.
Qed.

(* ===================================================================== *)
(** ** p2: the time word's join and store, then the os byte             *)
(* ===================================================================== *)
Lemma dh_p2 : forall (Q : machine_state -> Prop) (SP A c0 c1 c2 c3 : Z) (w : vmc) (P : list byte) (tx : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x6 x7 x9 x12 x13 x14 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 < A -> A + 96 <= SP ->
  0 <= c0 < 256 -> 0 <= c1 < 256 -> 0 <= c2 < 256 -> 0 <= c3 < 256 ->
  VAT psegs m (SP + 520) w -> u8ro psegs m (mv_prog w) P -> mem_inv psegs m -> u8_pre (SP + 520) w P -> mv_prog w + mv_prog_len w <= SP ->
  (A + 96 <= mv_prog w \/ mv_prog w + mv_prog_len w <= A) ->
  rw_cells psegs m (A + 16) (hdr8 (C4 tx) ZC8 ZC4 ZC4 ZC4) ->
  (forall (m' : word -> option byte) (y16 : word),
     VAT psegs m' (SP + 520) (set_pc w (snd (obyte (mv_frame_end w) P (mv_pc w)))) ->
     rw_cells psegs m' (A + 16) (hdr8 (C4 tx) (C8 (Z_to_bv 64 (c0 + 256 * c1 + 65536 * (c2 + 256 * c3)))) ZC4 ZC4 ZC4) ->
     u8ro psegs m' (mv_prog w) P -> mem_inv psegs m' -> munch (dh_W SP A) m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 (Z_to_bv 64 (Z.shiftl c3 8)) x6 x7 (Z_to_bv 64 A) x9 (Z_to_bv 64 (mv_frame_end w))
                      (Z_to_bv 64 (snd (obyte (mv_frame_end w) P (mv_pc w)))) x12 x13 x14
                      (Z_to_bv 64 (fst (obyte (mv_frame_end w) P (mv_pc w)))) y16 (Z_to_bv 64 c2)
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P8_J5) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 (Z_to_bv 64 (Z.shiftl c3 8)) x6 x7 (Z_to_bv 64 A) x9 (Z_to_bv 64 (mv_frame_end w)) (Z_to_bv 64 (mv_pc w))
                   x12 x13 x14 (Z_to_bv 64 c0) (Z_to_bv 64 (Z.shiftl c1 8)) (Z_to_bv 64 c2)
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P8_TJ) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB A0 ASP C0R C1R C2R C3R V PB MI PRE PLO PSEP HDR K.
  unfold P8_TJ, P8_J5, hdr8, ZC4, ZC8, dh_W in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc w WF) as R1. pose proof (wf_frame_end w WF) as R2. pose proof (wf_prog w WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584); (A + 16, A + 96)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  rewrite <- (unsigned_lit8 c0 C0R), <- (unsigned_lit8 c1 C1R), <- (unsigned_lit8 c2 C2R), <- (unsigned_lit8 c3 C3R).
  vat_open V.
  (* or a5,a6,a5 ; or a6,t0,a7 ; sll a6,a6,16 ; or a5,a5,a6 ; sd a5,24(s0) ; bgeu a1,a0 *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (unsigned_lit8 c0 C0R), (unsigned_lit8 c1 C1R), (unsigned_lit8 c2 C2R), (unsigned_lit8 c3 C3R) in HDR |- *.
  first [ rewrite (time_joinO c0 c1 c2 c3 C0R C1R C2R C3R) in HDR
        | lazymatch type of HDR with ?T => fail 1 "the time word's form is not time_joinO's:" T end ].
  destruct (Z.ltb_spec (mv_pc w) (mv_frame_end w)) as [LT|GE].
  - rewrite (obyte_lt _ P _ LT) in K. cbn [fst snd] in K. auto_br.
    destruct (nth_error_in P (mv_pc w) ltac:(lia) ltac:(lia)) as (b & NB & ZB). rewrite ZB in K.
    rd_byte w P (mv_pc w) b NB PB RD.
    zstep.   (* j +0x35d4 *)
    eapply K; [vat_close; eassumption| exact HDR| exact PB| eassumption| exact MU| exact WM].
  - rewrite (obyte_ge _ P _ GE) in K. cbn [fst snd] in K. auto_br.
    zstep.   (* li a5,0 *)
    eapply K; [vat_close; eassumption| exact HDR| exact PB| eassumption| exact MU| exact WM].
Qed.

(* ===================================================================== *)
(** ** p3: the os byte's store, then the xflags byte                    *)
(* ===================================================================== *)
Lemma dh_p3 : forall (Q : machine_state -> Prop) (SP A c5 : Z) (w : vmc) (P : list byte) (tx tm : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x12 x13 x14 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 < A -> A + 96 <= SP -> 0 <= c5 < 256 ->
  VAT psegs m (SP + 520) w -> u8ro psegs m (mv_prog w) P -> mem_inv psegs m -> u8_pre (SP + 520) w P -> mv_prog w + mv_prog_len w <= SP ->
  (A + 96 <= mv_prog w \/ mv_prog w + mv_prog_len w <= A) ->
  rw_cells psegs m (A + 16) (hdr8 (C4 tx) (C8 tm) ZC4 ZC4 ZC4) ->
  (forall (m' : word -> option byte),
     VAT psegs m' (SP + 520) (set_pc w (snd (obyte (mv_frame_end w) P (mv_pc w)))) ->
     rw_cells psegs m' (A + 16) (hdr8 (C4 tx) (C8 tm) ZC4 (C4 (Z_to_bv 64 c5)) ZC4) ->
     u8ro psegs m' (mv_prog w) P -> mem_inv psegs m' -> munch (dh_W SP A) m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 A) x9 (Z_to_bv 64 (mv_frame_end w))
                      (Z_to_bv 64 (snd (obyte (mv_frame_end w) P (mv_pc w)))) x12 x13 x14
                      (Z_to_bv 64 (fst (obyte (mv_frame_end w) P (mv_pc w)))) x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P8_J6) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 A) x9 (Z_to_bv 64 (mv_frame_end w)) (Z_to_bv 64 (mv_pc w))
                   x12 x13 x14 (Z_to_bv 64 c5) x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P8_J5) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB A0 ASP C5R V PB MI PRE PLO PSEP HDR K.
  unfold P8_J5, P8_J6, hdr8, ZC4, ZC8, dh_W in *.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_pc w WF) as R1. pose proof (wf_frame_end w WF) as R2. pose proof (wf_prog w WF) as R3. unfold zu64 in R1, R2, R3.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  pose proof (munch_refl [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584); (A + 16, A + 96)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  rewrite <- (unsigned_lit8 c5 C5R).
  vat_open V.
  (* sw a5,36(s0) ; bgeu a1,a0 *)
  zstep. zstep.
  rewrite (unsigned_lit8 c5 C5R) in HDR |- *.
  destruct (Z.ltb_spec (mv_pc w) (mv_frame_end w)) as [LT|GE].
  - rewrite (obyte_lt _ P _ LT) in K. cbn [fst snd] in K. auto_br.
    destruct (nth_error_in P (mv_pc w) ltac:(lia) ltac:(lia)) as (b & NB & ZB). rewrite ZB in K.
    rd_byte w P (mv_pc w) b NB PB RD.
    zstep.   (* j +0x35f8 *)
    eapply K; [vat_close; eassumption| exact HDR| exact PB| eassumption| exact MU| exact WM].
  - rewrite (obyte_ge _ P _ GE) in K. cbn [fst snd] in K. auto_br.
    zstep.   (* li a5,0 *)
    eapply K; [vat_close; eassumption| exact HDR| exact PB| eassumption| exact MU| exact WM].
Qed.

(* ===================================================================== *)
(** ** p4: the xflags byte's store, the hcrc flag and the extra flag    *)
(* ===================================================================== *)
Lemma dh_p4 : forall (Q : machine_state -> Prop) (SP A b0 c6 : Z) (w : vmc) (tx tm osw : word) (m : word -> option byte)
    (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 < A -> A + 96 <= SP -> 0 <= b0 < 256 -> 0 <= c6 < 256 ->
  VAT psegs m (SP + 520) w -> mem_inv psegs m ->
  rw_cells psegs m (A + 16) (hdr8 (C4 tx) (C8 tm) ZC4 (C4 osw) ZC4) ->
  (* the extra field is there *)
  (forall (m' : word -> option byte) (y11 y12 y14 y15 : word),
     Z.land (Z.shiftr b0 2) 1 <> 0 ->
     VAT psegs m' (SP + 520) (set_bits w (Z.shiftr b0 3) 5) ->
     rw_cells psegs m' (A + 16) (hdr8 (C4 tx) (C8 tm) (C4 (Z_to_bv 64 c6)) (C4 osw) (C4 (Z_to_bv 64 (Z.land (Z.shiftr b0 1) 1)))) ->
     mem_inv psegs m' -> munch (dh_W SP A) m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 A) x9 (Z_to_bv 64 5) y11 y12 (Z_to_bv 64 b0) y14 y15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P8_XTR) fc None m' (seg_rom psegs))) ->
  (* no extra field *)
  (forall (m' : word -> option byte) (y11 y12 y14 y15 : word),
     Z.land (Z.shiftr b0 2) 1 = 0 ->
     VAT psegs m' (SP + 520) (set_bits w (Z.shiftr b0 3) 5) ->
     rw_cells psegs m' (A + 16) (hdr8 (C4 tx) (C8 tm) (C4 (Z_to_bv 64 c6)) (C4 osw) (C4 (Z_to_bv 64 (Z.land (Z.shiftr b0 1) 1)))) ->
     mem_inv psegs m' -> munch (dh_W SP A) m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 A) x9 (Z_to_bv 64 5) y11 y12 (Z_to_bv 64 b0) y14 y15 x16 x17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P8_NMF) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 A) x9 x10 x11 (Z_to_bv 64 7) (Z_to_bv 64 b0)
                   (Z_to_bv 64 (bv_swrap 32 (Z.shiftr (bv_wrap 32 b0) 1))) (Z_to_bv 64 c6) x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P8_J6) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB A0 ASP B0R C6R V MI HDR KX KN.
  unfold P8_J6, P8_XTR, P8_NMF, hdr8, ZC4, ZC8, dh_W in *.
  pose proof (munch_refl [(SP + 520 + 16, SP + 520 + 24); (SP + 520 + 576, SP + 520 + 584); (A + 16, A + 96)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  destruct (res_flagsO b0 B0R) as (EH & EF & EB & _ & RF & _).
  rewrite <- (unsigned_lit8 b0 B0R), <- (unsigned_lit8 c6 C6R).
  vat_open V.
  (* sw a5,32(s0) ; beqz a2 (7: no) *)
  zstep. zstep. auto_br.
  (* addw a5,a2,-1 ; and a4,a4,1 ; srlw a2,a3,2 ; sw a2,1096(sp) ; sw a5,1100(sp) ; sw a4,84(s0) ; bnez a5 (6: yes) *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. auto_br.
  (* +0x366c: addw a0,a5,-1 ; and a1,a2,1 ; srl a2,a2,1 ; sw a2,1096(sp) ; sw a0,1100(sp) ; beqz a1 *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  rewrite (unsigned_lit8 b0 B0R) in V, HDR |- *. rewrite (unsigned_lit8 c6 C6R) in HDR.
  first [ rewrite EH in HDR | lazymatch type of HDR with ?T => fail 1 "the hcrc cell's form is not res_flagsO's:" T end ].
  first [ rewrite EB in V | lazymatch type of V with ?T => fail 1 "the reservoir word's form is not res_flagsO's:" T end ].
  first [ rewrite EF | lazymatch goal with |- ?G => fail 1 "the last branch's form is not res_flagsO's:" G end ].
  destruct (Z.eq_dec (Z.land (Z.shiftr b0 2) 1) 0) as [FZ|FNZ].
  - rewrite FZ. auto_br.
    eapply KN; [exact FZ| vat_close; eassumption| exact HDR| eassumption| exact MU| exact WM].
  - auto_br.
    eapply KX; [exact FNZ| vat_close; eassumption| exact HDR| eassumption| exact MU| exact WM].
Qed.

(* ===================================================================== *)
(** ** the five pieces as one: +0x32d4 -> the extra field or the name flag *)
(* ===================================================================== *)
Definition dh_ob (v : vmc) (P : list byte) (j : nat) : Z * Z := obn (mv_frame_end v) P (mv_pc v) j.
Definition dh_b0 (v : vmc) (P : list byte) : Z := fst (dh_ob v P 0).
Definition dh_fe (v : vmc) (P : list byte) : Z := Z.land (Z.shiftr (dh_b0 v P) 2) 1.
Definition dh_vmc (v : vmc) (P : list byte) : vmc := set_bits (set_pc v (snd (dh_ob v P 6))) (Z.shiftr (dh_b0 v P) 3) 5.
Definition dh_hdr (v : vmc) (P : list byte) : list cell :=
  hdr8 (C4 (Z_to_bv 64 (Z.land (dh_b0 v P) 1)))
       (C8 (Z_to_bv 64 (fst (dh_ob v P 1) + 256 * fst (dh_ob v P 2) + 65536 * (fst (dh_ob v P 3) + 256 * fst (dh_ob v P 4)))))
       (C4 (Z_to_bv 64 (fst (dh_ob v P 6)))) (C4 (Z_to_bv 64 (fst (dh_ob v P 5))))
       (C4 (Z_to_bv 64 (Z.land (Z.shiftr (dh_b0 v P) 1) 1))).

Lemma dh_s5 : forall (Q : machine_state -> Prop) (SP A : Z) (v : vmc) (P : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SP -> SP + 1328 <= 2^64 -> 0 < A -> A + 96 <= SP ->
  VAT psegs m (SP + 520) v -> u8ro psegs m (mv_prog v) P -> mem_inv psegs m -> u8_pre (SP + 520) v P -> mv_prog v + mv_prog_len v <= SP ->
  (A + 96 <= mv_prog v \/ mv_prog v + mv_prog_len v <= A) ->
  rw_cells psegs m (A + 16) (hdr8 ZC4 ZC8 ZC4 ZC4 ZC4) ->
  (* the extra field is there: at +0x3684 *)
  (forall (m' : word -> option byte) (y5 y11 y12 y13 y14 y15 y16 y17 : word),
     dh_fe v P <> 0 ->
     VAT psegs m' (SP + 520) (dh_vmc v P) -> rw_cells psegs m' (A + 16) (dh_hdr v P) ->
     u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' -> munch (dh_W SP A) m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 y5 x6 x7 (Z_to_bv 64 A) (Z_to_bv 64 (A + 16)) (Z_to_bv 64 5) y11 y12 y13 y14 y15 y16 y17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P8_XTR) fc None m' (seg_rom psegs))) ->
  (* no extra field: at the name flag, a0 = nbits = 5 *)
  (forall (m' : word -> option byte) (y5 y11 y12 y13 y14 y15 y16 y17 : word),
     dh_fe v P = 0 ->
     VAT psegs m' (SP + 520) (dh_vmc v P) -> rw_cells psegs m' (A + 16) (dh_hdr v P) ->
     u8ro psegs m' (mv_prog v) P -> mem_inv psegs m' -> munch (dh_W SP A) m m' -> wmono psegs m m' ->
     evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 y5 x6 x7 (Z_to_bv 64 A) (Z_to_bv 64 (A + 16)) (Z_to_bv 64 5) y11 y12 y13 y14 y15 y16 y17
                      x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 P8_NMF) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 A) x9 x10 x11 (Z_to_bv 64 0) x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 P8_RD0) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_A8M_rd ()) [] "#'r`p%1p%2p%3p%4p%5p%6p%7p'2p'3p'4g0000p-0pB1000g0017S10Q1!s1$US11g002^S12g003>S13g003aS14g004?S15Q!s%$g004dS16O1O1S17O1S18!s2%9O1Q13Q14Q!sR'Q18O1S1:O1S1;O1S1<O1S1=O1S1>g005IQ19O1!t_%S1?g005kQ!t?$6WS1@!sh$!t7&AO1Q1>O2!t0'!su$B!s;$!s%tg007<S1Cg007XS1D!uF-!s%>@!s+'!s/+!u1&EO1!s$CfRO2Q!t?$86S1FfSQ!tD3!s~+5Q1AO!s~$G!sl22g008SS1H!sc'!tN&I!s6$<O1O2S1J!sM$90S1Kg009LS1LfS!tK$Q1FfT!tF4!u3$S1M!t2%S1NO2fU!sj%jS1Og00;1S1PfRQ1FfV!se1@!wm$!s$'S1QO2fTO4g00<8S1RQ1PfSg00=8S1SfUO1!sC&>CS1TQ1PfT!t6$?FS1UQ1FfYQ!sh$WfVO3!t~%Q1SfXO1g00@WS1VfXO1O2fZ!s]$AfS1W!uM&ZQ1NO2Q1SfYO1!uc'!s5&Q1V!s<%fZO2!s`$B@S1XQ1PfXQ1Ff[!uJ$!{%$Y!sE$CES1Zg00DVS1[g00EfS1\Q1[!s%%O5S1]O4Q1?!yt>G6S1^g00GOS1_!}8%GiS1`fdfcO2Q1LO3O1Q1OQ1Pf9Q1Ffg!uq$S1ag00I;S1bfefdO2O4Q!tx%:!sK&!tp%JNS1cfffe!sH%!w/$;Q1SfgO1ffO4Q!v}%<O2S1dg00KaS1eg00LdS1ffkfjO2fgf=O3g00N5S1gQ1Pfhf>!s7$O8S1hQ1Pfng00P8S1ig00Q9S1jffg00R:S1kQ1=fmO2S1lfefdf>fbfaQ!s=%lO2S1m!s3%Q1Ffl!u'$O2!s8'D!{E$S1nO2S1of=f<f;f:f9f8f7fXfWfVfUfTfSfRfQfPfOfNfMfLfKOOfh!sj%g00R`O2fgg00T3S1pQ1>O1S1qf?g00TUS1rQ1PO1O7O3!#4%$!s+Gi203y17pB1120i213y16!s3$1i223y15!s3$2i233y14!s3$3i243y13!s3$4i253y12!s3$5i263y11!s3$6i272y!sf%7i282m'!s2$8!yZ>Q!yM$Q1`!xv%!yH$!yF/h!yF&sQ1b!xw,!yA,h!w<$Q1cfgff!y<3hO1fgO4Q1dQ1eQ1fflfkO2fhf=O3Q!x{%if>O3Q!xv%oQ1iQ1jfg!xP&nO2fffef>fcfbQ1l!xZ,m!xZ+!xG3Y!xI=OOfi!xG+U]O2fhQ1qf?Q!x5X!x-%!x#%!wx%!wq%!wj%!wc%!w\%!wV%!wP%f5Q!#41$_!#41$]f\!{r$W0S1tg00WKS1uf^O1Q1tQ!~0'XWS1vQ1Ff`!wS&w!{D$8O1S1x!wz+tQ1KQ1LQ1wO2!s4$!#4I$wg00Y7S1yO2S1zQ1J!sD&!t&&Z@S1{g00Z`S1|Q19f]O2!#4y$^O1!s}&Cg00[@S1}f^O1g00\IS1~!sF$!t7+!s5$!s\'2!t[-S!s8'W!#6&+!sQ1w!#6E%z!sS+!s$3!y5&b!y5&Z!y5&aO2!x],!s:&`O2!xg%!yB'LO2S20!~@1fJfIfHfGfFfEfDfCfBfAf@f?OOf\!y7+]YO2S21f[Q1qf]!y:/f0Q1uf`!wj-Q!we%c!we%22Q!w]622!w]/22Q!wX$23!wX1Q1{Q!wN%`!wN'a!wN,Q1}faO1Q1~!s<$!wD-a!sR,!wD1a!wD4!sQ0!td%CQ23!sS+!wD5!u\1d!u\&4!u\84!u\04!u\&5!u\;a!u\'b!u\1b!u\%b!u\1b!sR,!u\1b!u\4!sQ0!td%CQ25!sS+!yx8f!yx&^!yd&e!}X%f[fZfY!s:&dO2!z2%Q20!#978!yu3OOf`Q21f_Q1qfa!y`3!vx-f!vx$!vu71a!vu/1a!vu&6!vu;d!vu'e!vu1e!vu%e!vu1e!sR,!vu1e!vu4!sQ1a!vu&6!sS+!yQ6!ss%s!u70s!u7&7!u7;e!u7'f!u71f!u7%f!u71f!sR,!u71f!u74!sQ1s!u7&7!sS+!y+6j!y+&b!xp&iO2faf`f_f^f]!s:&hO2!y>%Q20!#9z>!y4,OOfdQ21fcQ1qfe!y+3!u7%Ffj!y%$!vZ0Ffk!}8&8!vd&9!vd;h!vd'i!vd1i!vd%i!vd1i!sR,!vd1i!vd4!sQ028!vd&9!sS+!xs4!u1'l!u1&:!u1&;!u1;i!u1'j!u11j!u1%j!u11j!sR,!u11j!u14!sQ02:!u1&;!sS+!xm4n!xm&fQ!#E[%c!#E[$m!xq%Q20!#3&+!#E-C21fgQ1qfi!x_3!v?'n!~b&yO2!v9;l!v9'm!v91m!v9%m!v91m!sR,!v91m!v94!sQ1Ffo!ws&<O!#LW&2<!th&!se&!xT2!tv1m!tv'n!tv1n!tv%n!tv1n!sR,!tv1n!tv4!sQ1Ffp!tv&=!tv,=!tv+n!tv/!xA&r!xA&j!}t&qO2fifhfgfffe!s:&pO2!xZ%Q20!~M,!xW?OOflQ21fkQ1qfm!#868!v:'o!v:'p!v:1q!v:%q!v:1!s<$V!s<-!v:'q!v:4!sQ1Ffs!v:&>!v:,>!v:+q!v:1!tS'r!tS%r!tS1!s<$V!s<-!tS'r!tS4!sQ1Fft!tS&?!tS,?!tS+r!tS,!we&v!we&n!wQ&uO2fmflfkfj!#I8&ftO2!ww%Q20!}L,!wm?OOfpQ21foQ1qfq!}66}ft!uo%t!uo1u!uD%u!uo4u!uo4!sQ1Ffw!uo&@!uo,@!uo+u!uo/!t;'v!sh%v!t;4v!t;4!sQ1Ffx!t;&A!t;,A!t;+v!t;'!w&&z!w&&r!vn&yO2fqfpfofnf!#S[%fxO2!w<%Q20!|-,!w2?OOftQ21fsQ1qfu!w&6~fx!u+%x!uW4y!uW4y!sQ%!s?&Ff{!uW&B!uW,B!uW+y!uW,!s{-z!s{4z!s{%!s?&Ff|!s{&C!s{,C!s{+!sL$!vR+~!vR&v!v>&}O2fuftfsfrfq!s:&|O2!vd%Q20!zs,!vZ?OOfxQ21fwQ1qfy!#>G8Sf|!u?4}!u?%}!u?&p+01@!uB&D!uB,D!uB+}!uB'~f~O1Q10Q1}!s[$!s3$g00^nS2Ef1!s:$f0g00`ES2Ff;O5!vq$!z`%Lg00`dS2GQ!#fp&aAS2H!s]+Q2FO4S2IO3S2JO2Q1KQ2J!#`[,<O1O1S2KO1S2L!{a,!t>$bQS2M!s~%Q!sh%N!u?%2Nf!xK/!tX&Q!tS'Q2Hf2p+01Af1!tN&OO3S2P!tN&PQ!t901Q!t4,!sN$Q!t4&Qf!|0-p+01F!x_&}!xK%p+01EO2f|f{fzfyfx!s=,DO2fwfvfuQ20!y$'!|\'!xs9OO!wx%21f~Q1q!u5$!xk3!u_74p+01Cf3!u_$O3S2R!u\&R!u\14!u\-Hf5!ts$f4!s\+!#f$%2Sf5!s[$2Ef6!uV$f5g00bnS2TQ2FO1f@!xm1!tZ0!sX'Q!sS&O4S2UO3S2V!tb&V!tb15!tb-!sN$W!tT&Wf6!xNB7!wV$f6!t9/XO3S2Y!t9&Y!t916!t9-!sN$Z!t9&Zf7!xS1K!xS%!vu$!x?,JO!yh$B!w^$!wp$f~!xv/I!xv'Q20fyfx!xl%!xi?!x_%EQ2!|9$D!xb&F!xbG9p+01Hf8!us,O3S2[!up&[!up19!xg0:!t{$f9!sa1\!v'&\f:!xl';!ul$f:!sO$!sR&1S2]fE!xo>!s[,]O4S2^O3S2_!te&_!te1:!te-!sN$`!tR&`f;!xjB<!wm$f;!t4&aO3S2b!t4&b!t41;!t4-!sN$c!t4&cf<!xe1P!xe,H!xE,O!xe%G!wa$!wv$!ws$p!y31N!y34Q20f~f}!~y,!x~;!xt%J!xt&I!xt&K!xtG>p+01Mf=!u}$O3S2d!uz&d!uz1>!xo0?!u#$f>!s\+e!v0&ef?!xj'@!uq$f?!xg$]O1S2ffJ!xe>!sV,fO4S2gO3S2h!t[&h!t[1?!t[-!sN$i!tM&if@!xeB!vx$Pf@!t4&jO3S2k!t4&k!t41@!t4-!sN$l!t4&lfA!xe1U!xe,M!x?,T!x?%L!wR$!wg$!wd$p!y31S!y34Q20p!y6+p!#364!x~;!xt%O!xt&N!xt&P!xtG!t5$RfB!v4$O3S2m!v1&m!v11C!xt0!tp$SfC!s\+n!v?&nfD!xt'!{Q$TfD!xt$fO1S2ofO!xt>!sV,oO4S2pO3S2q!t[&q!t[1D!t[-!sN$r!tM&rfE!xtB!w/$UfE!t4&sO3S2t!t4&t!t41E!t4-!sN$u!t4&ufF!xt1Z!xt,R!xN,Y!xN%Q!wR$!wg$!wd$p!yB1X!yB4!xt&!yE%p!#3E:p!y5C!y'%T!y'&S!y'&U!y'G!tD$WfG!vC$O3S2v!v@&v!v@1H!y'0!u#$XfH!s\+!#kQ%2wfI!y''!{o$YfI!y'$oO1S2xfT!y'>!sV,xO4S2yO3S2z!t[&z!t[1I!t[-!sN${!tM&{fJ!y'B!w>$ZfJ!t4&|O3S2}!t4&}!t41J!t4-!sN$~!t4&~fK!y'1_!y',W!x],^!x]%V!wR$!wg$!wd$p!yQ1]!yQ4!y'&!yT%p!#3c:p!yDR!y:%Y!y:&X!y:&Z!y:G!tS$\fL!vR$O3S30!vO%30!vO1M!y:0!u6$]fM!s\+1!v]%31fN!y:'!tb$^fN!y:$xO1S32fY!y:>!sV+32O4S33O3S34!t[&4!t[1N!t[,!sN%5!tM&5fO!y:B!xB%fO!t4&6O3S37!t4&7!t41O!t4-!sN$!#cX%38fP!y:1d!y:,\!xl,c!xl%[!wR$!wg$!wd$p!y`1b!y`4!y:&!yc%p!#4%:p!yS^!yF%^!yF&]!yF&_!yFG!t_$afQ!v^$O3S39!v[&9!v[1R!yF0!uB$bfR!s\+!#e8%3:fSO!$/<$cM!t60!|^$cfS!#Ka&3;fO!t'&!#zB%ddS3<Q3<g00eBS3=Q1Bg00eiS3>g00fIS3?Q1BQ3;O2S3@Q1D!$3w$2O2S3A!s5$@!s%~!s%~!s%%!$6;$3BO1!s$~!s$BS3CO2!vx,Q3<Q3>Q3;!s9,S3D!w@-3!x-+!sQ$<Q!w|$!sZ$@Q1!#9T$3CO2S3E!s|8I!t</S3F!sw0>Q!s\1!tW+!vK,GO2S3H!s\0AQ3D!s7&!{U'3F!z[&F!yK/!sI1D!{\&D!{\0!sA$H!sA&H!sA&!s$/!uv=!zj$!{g/!~j$dfT!{g+IO2S3J!{-1KQ!wH9I!vE/L!wHIJ!wH1M!s|8!wH2N!wH3M!wH2IQ!w;%O!sO0KQ3L!w;3!#Zs%3N!w;=L!vx&L!w;5O!sA&O!w;4!#7L+i!#7L+a!#6~+h!#6~$`p+01_p+01^p+01]p!#7r0g!#7r3!#7L%!#7u$p!#>J:p!#7e]!#7L$c!#7L%b!#7L%d!#mY7!yeD!tq$ffV!ye+P!x8/!xd&!xa5P!s9-!y\H!tG4!v?$gfW!tG+QO2S3R!z'1S!tH5Q!z'4T!z'3S!z'2Q!z'&U!sO0!ti+R!uf1!t2%!t,,V!zP3T!zP&T!zP=!#]h%3V!zP5U!sA&U!zP6!v[LYp+01hfX!v[+WO2S3X!v[1Y!v[5W!v[4Z!v[3Y!v[2W!v[&[!v[9X!v[4W!t,/\!v[3!#_?%3Z!v[=\!v@&\!v[5!#][%3[!v[2!~',m!~',e!}],l!}]%d!|G$!|D$p+01ap+01`!sL,k!sL%!~L-!~'&\p!#C6:p!~?c!~'%g!~'&f!~'&h!~'Y!tq$jfZ!y,+]O2!y&/!y#5]!y#2!x|3!t=@!v5$kf[!t=+^O2S3_!t@;>Q3^!yc&`!yc9_!yc4^!yc/a!yc3<!sJ'!{;2b!y{&b!y{=a!y`&a!y{5`!sA&`!y{4!v8L]p+01lf\!v8+cO2S3d!v8>c!v8&e!v89d!v84c!ug/f!v89c!v84g!v8&g!v8=f!uu&f!v85e!sA&e!v80!}3+21!}3,i!|e+20!|e%h!{O$!{L$p+01ep!#:S$!}3'o!sL%!}T-!}3&!#<p7p!}Gh!}3%k!}3&j!}3&l!}39!xbC!tq$nf^!xb+hO2!x_>h!x_$!x\9!t&4!uz$of_!t&+iO2!y$4i!xW/j!y$9i!y$4k!y$&k!y$=j!xe&j!y$5!sy$!zx%l!sL&l!y32!uUFa!y=$f`!uU+m!uU6m!u+/n!uU9m!uU4o!uU&o!uU=n!u/&n!uU8m!uU&p!sL&p!uU-!{`,5!{`,m!{`,4!{:%l!y|$!yy$p+01ip!#80$!sL'3!sL%!|%-!{`&!#:M7p!{th!{`%o!{`&n!{`%20!{`9!x#=cp+022fb!x#+q!x#6q!s8-!w|7!sw/d!v/$fc!sw+r!x@4!$A|%3s!x@=>Q3r!sY/!#g$%3t!xP8r!xP&u!sL&u!xP0!t}@e!xT$fd!t}+v!t}4!#dT%3w!t}@v!sY/x!tW&x!t}8v!t}&y!sL&y!t}+!zM,9!zM+21!z#,8!z#$!yr%o!xf$p+01mp!#5J$!sL'7!zM%!zn-!zM&!#7g7p!zah!zM$23!zM%22!zM&4!#\g:!wO5gp+026ff!wO&!wL4z!wL&z!wL?!sw/h!v%$fg!xH+{!su/|!wB&|!wh8{!wh&!#h2%3}!wh-!t@=i!wi$fh!t@+~!t@-4!#eU%40!t@8~!t@%41!sL&1!sL+!y$'=!y$,5!xZ,<!y$%4!wD$!wA$!yI$!y<$!sL,;!y$%!yI-!y$&!#5/7p!y<h!y$%7!y$&6!y$&8!y$<!vj1kp+02:fj!x}+!vg,2!vA&2!vg7!sj/l!uq$fk!sj'!w$%3!se&3!se&g00foS4!v`$=!#cb/m!w#$fl!sf&O2Q11g00h9S45Q44f0!sT0n!sg$fm!#pl%!#69$!t]/!sG,!uI2Q1DQ3BO1S46O3Q11!t&5op+02>fn!#k\%!tX$!sL5pp+02?fo!#eb%!t~'iES47f!wD$@fpQ2Ff{O5Q1!#y#0!sE-!tk$!sB9!$,&+O2Q47frp+02Afq!s@'f|!t$5!sJ3!t,4!sG,]!t$,sp+02BfrQ2]f}!s{5!sE-!sv4!sB,f!sv,tp+02CfsQ2ff~!sv5!sE-!sv4!sB,o!sv,up+02DftQ2!|c$@!sy5!sH-!sy4!sB,!x>&g00jZS48!$=/$2H!$=/$49p+02!s8$!#{2-Hfv!s9$fu!wt&!}:$fpO6Q1UQ49f8!sE$O3S4:eQ4:g00l3!t$&I!t$&;Q44!$2Y1w!t;$fv!#xm&4!#3b%F!{/3!sO,!{/346Q48Q4;f!u/%Q4<f0g00mNS4=!sf$}p+02G!{[%_Q10fv!s:-3S4>eS4?Q4>Q!sV&~!v+$!sV-x!s:-3S4@eS4AQ4@p-0!tn&!s%-g00mhS4Bg00nHS4Cg00o4S4Dg00o`S4E!sI$10IS4F!uP$xO2Q!s<$Q!s7&oO2S4G!s:1fO2S4H!s:1]O2!s1'FO2S4IO3!s$%g0112S4JO2g011^S4KQ4C!$O$$2!s0$g012>S4L!ss$L!t_%2\S4MQ10O1f2g013:S4NQ10f5O2S4OO4f1!sQ%Q!s=%4O2S4Pf3!s5&6O2O4O4g013XS4Q!sn$g0146S4Rg014ZS4S!s;'5ES4Tg015dS4UQ4Ug016DS4Vg016dS4WQ!sQ&Q4TQ!sG$Q!sB$7HS4X!tz%83S4YQ10Q3BO2S4Zg018VS4[Q!s<%!$~J&2S4\!tb$9=S4]O7Q1pQ4UO1Q4R!t27Q!tI9Q!tD$!t%'EO2S4^Q4[Q4ZO4Q!s}kAO2S4_!s}$^!s}n6O2S4`!s}$_!s}Ig019]S4a!sB::AS4b!sB7f8O6S4c!tdB\Q!wk,@!wk+d!ti&S4e!tn/a!umV!ub%\!sw+fQ4eO7S4gO8!s$'g01:e!sj,VO2S4hg01;Gf0f2Q4=g01<9S4ig01<YS4j!~d%!s6$=9f0f2O2Q4jO3dg01=e!uB$Lf1O3O4S4ki294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1pB012<i2=4__x2!s4$=i2>4__x3!s4$>i2?4__x4!s4$?i2@4__x5!s4$@i2A4__x6!s4$Ai2B4__p!sz%B!#4R7Q1Cf5f1O2!s/%!y=$lQ4lQ1Cf3f6O2Q1tf:Q4l!#@v$!s?%6!$Ej$!$ygE<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$Bf!tT$y!#8[/zp+02Ify!#8['mO2!sG:!#;x4!sB,]!sB>!#>M+fzQ4m!sL:FO4S4nO3f5f6f7f8f`O<i2C7__arith!x'$Ci2D6heq_fe!s6$Di2E!s6$pc!s6$EO6Q!#9M%AQ4@Q10Q!#70%!#7-&!#6;%1O2Q!#62%!~K<!{sUg01>DS4o!uU$LO2S4p!|'$`!|'+q!|[Cg01>gS4rQ!sl%2LO2!sc&!}^F!t+DQ4rg01?N!s4$!tu%IO2Q1BO3S4s!t7+O8Q4hQ4k!|`%!|T%!|K%!|C%!s_$!#HZ%f!#L]$f!#L\3!{R%Kf1Q1HQ!%80%;!#4+$t!{;012<f0!#?a/4n!#?S-f>O2!xl%!xb%!xX%!xG5!#<9$!xE,!#4{V!wv%!v8$4!}Y$u!#7j&!s^AuQ4rQ!v`-!v^;!#L1+46!#Ke%6Q!v-%f0!u[%O8Q1UQ4;!#Cc$FO3S4veQ4vQ!#Dc'J!#Ca%w!#B\$G!|_0x!s9$fw!#EH%f0Q!#Bp-!#B@-w!s:-3S4xeQ4x!#Bm/I!sS-y!s:-3S4yeQ4y!#5>/!wU4!#@H,2O2S4zf!}3'3!{:%!}5Bf!#<|C!xO:!#;s85O6Q!#;30gO8!{OC!#8d$!#8\$!#8&6Cf!#3Q$1tf4Q1Cf2f3O2S4{!#7j%{!#8'$4!#7j5!#7X6!#7F%z!x>0{!x`$fz!$<V&4|O2f{Q4|!sL:o!xd$5f\O6!|C5!#JW%w!yr%GO3S4}eQ4}g01@1p+02Lp+02K!xW$!y1$!sM$p!#Kb'p+02Dp+02Cp+02Bp+02Ap+02@p+02?!#W,+!$Xs$2>p+02!#Wd$p+02;p+02:p+02!zv$!tR$7p+026p+025p!#X,:p!#^C5p!#Wu>!#y39?!%9v%0!|V&L!$vQ$!#Uh$!$D=+g01ACS4~!{X&JO!tT$I!|<&JO1O3O3!%:0,1Q1Sp+02K!sO%J!%@L'2O2Q1eQ4Bg01BU!t'%O2S50g01C5S51!y]'F!t_&O!~7%52!%;B%FQ5!#^Y$MO1S5!|E&KQ50O1S5!#Ou$2Kf3O!%;:%!uJ$f4O3g01CUQ1PQ4BQ50Q!t75Q!t7&5!t7,5Q!t/&54O3S5!wY$Mf5!sW&P!sO$S57Q!#[E$df1!#3`1O!#33,~!s:-3S58eQ58!#3`/P!sS,p!$cf$!s=+3S59eQ59g01DeS5:!$un$!sD%2S5;O1!#6?%1{Q5;O1O2!}I,!#429zf!#8l'!#3~E!#=v@EJS5<Q!#<;%!#<0$NO2S5=O3!#G-/!#=BAg01EmS5>!#:AT!tL%!tR3!wc$?O3!s6'!$ju'!%N@%S5@O2!tq%!sg0\!sW'!x}$AO3Q5?O3!#;:'!#6I84O6O7g01FQ!sE7O5S5B!#?&D!#6Y,!#6S-CQ1Ff!vs%!#6X%!$oB,Ff1!zo%5@!zt%1Ff2!}{%!%C=$f3O2g01G5S5C!#?H0!#6k,!#6e$!{s,U!sh%53O!$p=%2T!su&!sD$!s7$p+01oO4!#6P$i2F4cstr!s4$F!#6^-g01GQS5DQ56Q57Q1{g01H\Q1]!wL$3eO:!%Fa%5!sE$]O4g01Idp+02Sp+02R!}S$fB!|K$!#Z%-p!$OW%2Op!$b4$FO4O3f!}\%p!#7_/Jp!#7d>!#7U,p!#7H~1lf{f5f4f3!$hs$!#h5$f0!#7+4S!#7+%5Q44!$]30Q1~fC!#6S$PQ1}fCO1!#`y+!#]A0p!$LG%2P!#3V$!#]G5!{=$!wD%1!tI,YO2Q1Zg01K6S5E!#:`$Q3<!t&3Cp+02Q!t4$!t&4!%'8$!%Sf-!#8i'2Q1SfE!u9%R!#8f'3O2S5F!%L$$p+02Wp+02VO2f;f4!#7r&f<f5O3g01L!wU$Zp+02Yp+02X!ti3!xT$Vp+01G!#eP0!sM>]!sHDf!sHD!#?O$!s9%!vV<!sX0!#p;$5G!vY/!{%%Tp!{h1p!x8&2Np+02!$_J%!w{&X!%T=046O2S5!$ec%Q5G!s?+!#{R1!s@%!wz-!z}$!#@[<p!|+^f}fxfsfnf5f3f2!$k0$!|$%f!%Ym'O!zG/[!#?p&!$]+-4~Q1~f!#?e%XQ1}f!#?b/X!yw&!sg'!{0%Q!{'>!~}$Yp!$bx$!{'6g01MLS5I!w5+Q1F!sj@!z+,g01NPS5JQ2L!sX@!#lg%O2Q5!$~;-!s%42K!$Py55K!t_C!zt%!tUE!#lN%!s$+1!}s73Q1SfL!wE%Z!}s+4!#C[$!}p%_p+02^O2!}d%!}p&=f6!v/%mp+02bp+02ap+02`!ta3!{H$^p!$aK$!#Nl$O!s9$!x0<!sX0!|]&!$OB-2!x%?!sc0!#3/,!vM8!sS0!w|0!wL8!sU0!$m`$5M!t$F!#\b$5N!wR,f!|`$\p+02[p!#5P1!uS$g01P?S5OQ5NQ1x!~#'Vp!#=`$!#3/,`!#3/&!~|,L!~|<L!~|3f6!s['M!t0%!#<PJ!#3YPfq!#3'%!sg$!#3O$!#3'%!#;l/b!#3$'P!#3$2P!za%_Q1}fP!#3$31!sg,!#3$DRp+02`p+01Q!#;,8!~{A!se0!yxC!sS0!yxE!sU0f!s}J!~F8!uv+!s`?!#wU%!sX$!#=g2R!w7%aO4Q!#=]-!s'$e!~k$!#=]+=!~w%?!sM,ip+02hO2f7f0O3S5Pg01P_!#Ni;!%Ng$S5Q!#Ni+Q!#Ni0R!t#&j!t+$O2S5S!t]$fNg01QiS5T!#MH%!uf2!|c$gp+01!$Pk'5UO2S5VQ1KQ5!$Ql$!sX$tQ1^!#]P&!tf'!%P:%5W!#KC%X!#a?+1FQ5W!tr$S5Y!w>'!sj15W!#8L9@Q17!#8=&Z!#8J-[O2S5\!t33!sk0@Q!sY1]O2S5^!tO8!vx&!u0$_!s{/!s?&NO2S5`!{['C!yU%!v#9!%Q0%5a!su&b!#d#,FQ5a!v#&c!ss-!#K_$i2G1xpB112GQ!w:%!wg2Z!y@$!wq$!}D'!wY$!x?$!sG$!#GT-p!$0_%!yw$1!$P#'5dO2S5eQ1CQ5d!sJ$!xC>m!uB&f!uB$!w31f!z4%!x=9fQ5[!sW6]!sW:!vV&!t22!s<&!#8[&!w?C!%R0$S5!%s[$!w<1g!t{/!#Or1GQ!v,%!vZ2\!|R'1!$RD&!s<$!w6'!|O6]!{n$!sL$!%5\/5hO2S5i!|T$h!|TA!%Rh%5j!w76j!w7?j!w76j!w7An!w78n!w7L3!#U}&k!w76k!w7Ai!{E6^!x^$!vg$!#L#0!{J0^!wn3_!zg$!sA&!w</lO2S5m!{O$!s|$_!w>=31!uA&!v25Q5n!w>?n!w>6n!w>@3!#Z=&o!wA230!wAM!#X4$S5p!wA6p!wAAm!{R6`!xh$!vC$!vb,S5q!{Z%`!{Z>a!zt$!sL$!%8G&5rO2S5s!{U$r!{U@33!u=&t!w=6t!w=?t!w=6t!w=A2!{U732!w:M4!t{&u!w:6u!w:As!{U6b!xa$!vb$!#T/'!{P0b!wl3c!zh$!sA&!w2&vO2S5w!{K$v!sJ$!w4>5!u7&x!z?&y!v^1x!#:8%z!w::x!w:$S5{!s]4]O2S5|!w@<4!t>&}!wC34!#<G%~!wFH6!u5%60!wF560!wFAw!{Z6d!xm$!vR$!vl&!s<$!{R>e!zq$!sL$!#LC&61O2S62Q1KQ61!{RA7!u5&3!{R563!wA%64!wA963!{U563!w>%65!w><6!{X86!{XM8!u%&6!w866!w8@!v1%!v^2f!xb$!vh$!#\?'!{X0f!wj3g!zu$!sA&!w8&7O2S68Q1CQ67!sJ$!w:>9!u7&9!w:69!#3f=69!w769!#3f@8!w488!w4M:!t{&:!w46:!w4A8!{F6h!x[$!v@$!vZ&!s<$!{F>i!ze$!sL$!#T8&6;O2S6<!{F$;!{FA;!u5&=!w26=!w2?=!w26=!w2A:!w28:!w2M<!t{&>!w26>!w2A<!{@6j!xY$!vb$!$I+'!{@0j!wd3k!z]$!sA&!w2&?O2S6@!{@$?!sJ$!w4>=!u7&A!w46A!w4?A!w46A!w4A<!w48<!w4M>!t{&B!w46B!w4A@!{@6l!x[$!v@$!vZ&!s<$!{@>m!z_$!sL$!$%n&6CO2S6D!{@$C!{@A?!u5&E!w26E!w2?E!w26E!w2A>!w28>!w2M!%eq%6F!w26F!w2AD!{@6n!xY$!vb$!vX&!{@2n!wd3o!z]$!sA&!w2&GO2S6H!{@$G!sJ$!w4>A!u7&I!w46I!w4?I!w46I!w4A@!w48@!w4MB!t{&J!w46J!w4AH!{@520!x[$!v@$!vZ&!s<$!{@=21!z_$!sL$!%A@&6KO2S6L!{@$K!{@AC!u5&M!w26M!w2?M!w26M!w2AB!w28B!w2MD!t{&N!w26N!w2AL!{@522!xY$!vb$!vX&!{@122!wd33!z]$!sA%!w2'OO2S6P!{@$!$i?$!w4>E!u7&Q!w46Q!w4?Q!w46Q!w4AD!w48D!w4MF!t{&R!w46R!w4AP!{@64!x[$!v@$!vZ&!s<$!{@/!#}X325!zb$!sO$!#hM3S6SO2S6T!{M$S!{MAG!uB&U!w?6U!w??U!w?6U!w?AF!w?8F!w?M!$`Q%6V!w?6V!w?A!v'$!ve56!xi$!vo$!ve4!{Z-!wJ97!zx$!sm$!sc'3GO2S6WO2S6X!wE$W!wEA!$aq%6Y!wE6Y!wE?Y!wE6Y!wEAH!wE8H!wEM!$G3%6Z!wE6Z!wEAX!wE98!xo$!vj$!v`/!vR$g01RFS6[!u7,I!ty$!$>A$3H!{P%\!tp'!s;'Q1V!sE+!s[$O2S6]!wG<K!uJ&^!wG6^!wG?^!wG6^!wGAJ!wG8J!wGM!$A|$S6_!so$S6`!wJ1_!t~$S6a!wM<\Q!vn'!vO&I!vO+!$KH$6^O2S6b!u[,!&$H%!sH+S6c!vj36`!uI,!tJ+!vM3_!vM6_!vMAK!vM8K!vMMM!vM&d!vM&e!vM1d!vM&f!vM<b!ua4e!ua-f!ua:d!ua6d!uaAL!ua8L!ua85T!ua6N!ua&!#lO56!#lO-S6h!t~4g!t~%!sZ3!t~?M!t54!s<&!t~3Q1tQ6h!s3$Q!tI5!s]%!$HY%6i!tV%!s\$Kf2!tV$i!tVA!#@~%!sY-!s<&!tV4!vT8P!tH&!#m8%!$zd$f3!tH$!#m8-S6k!tK6O!tK%!s\-!s<&!tK1!w64j!s^4!t<$!#6=0Q!tA8!$J:$!$0#$Kf4!s<,!tA2!ud1p+03!#B7%5!s`%5!s<,!s`+S6lQ5C!wi9R!vG&m!sl4Q6m!u15!so%!sf-T!sf$!sc%7O2S6nQ1Kf8!sG,!$DG$S6o!ss&S6pf7g01RbS6q!sq0V!sP&r!st%!%d?$f9!tY$r!sd&f1f0O4O1i2H3H38pB012Hi2I3H3!$gl$IQ6nQ6pg01S=S6s!~T+00!$F-&6o!y&%8O2S6t!t10!y,$S6uf6Q!tj2W!tj&v!sb%:!tj%:!s_$v!s_&!tj'!tc'J3H3!$im$JQ6tQ6uQ!t^7!vB&!uh&S6w!t#'!v1&!x4$S6xf5!tb+!t_&YO2f;!tW%;!s<,N!tY7K3H3!$kV$KQ6wQ6x!tY36q!{01v!t,%!u^3!x}&S6yO1S6zQ5CQ6y!#B#&!vJ'X!vJ&{!tq+S6|!tt'Q6{!sm&Q6sQ!s>%<!sb,!&rZ$!x['5f1O1Q1Kf=!sH,Z!sH/!u=+f0!sQ$6sg01SZQ6sf0O!$cv$Ii2L3H35!s3$Li2M3H39!v%$M!v<%f0O!$nM$LQ6zeg01T9!$Kj%K!s+$J!sm'N3H37!sP$N!sV%!s`+I!vy%!sp,!xd%!s6+K!s+$GS6}i2O3H3!$p7$OQ6cQ6}!s2%p+02;O6S6~i2P3H3!x%%PQ6]Q6~!s2%p+02^O6i2Q3H30!s:$Qi2R3H2!uF%RfyO5i2S3H2!|#%Si2T3H2!u&%TfxO5i2U3H2!|8%Ui2V3H2!tp%Vp+01OO5i2W3H2!zt%Wi2X3H2!yN%Xp+01NO5i2Y3H2!u7%Yi2Z3H2!ty%Zp+01PO5i2[3H2!tm%[i2\3H1!tm%\!t1+]3H1!tp%]i2^3H1!tp%^p+01QO5i2_3H1!ts%_i2`3H1!ts%`!t1+a3H1!ts%ai2b3H1!ts%bp+01RO5i2c3H1!ts%ci2d3H1!ts%d!t1+e3H1!ts%ei2f2H!tr%fp+01SO5i2g2H!tq%gi2h2H!tp%h!t-+i2H!to%ii2j2H!tn%jp+01TO5i2k2H!tm%ki2l2H!tl%l!t'+m2H!tk%mi2n2H!tj%np+01UO5i2o2H!ti%oi2p1H!s1$p!t&&!$Y7$TUS70!$5D25XQ5YO4!s=4\Q5^!s=6_Q5`!$5U%O3O3f0O2Q!s{6bQ5c!sM&f1!#A}0eg01UZQ5RQ5SO2efJO6Q1eQ!$68'O3g01V^S71!$6[%kp+02jO2S72p+02gfOf2f0Q71Q72fOfHf2fC!s4&HfAf2f;!s4&Af9f2f4f1O6!s$%i2q4MU1'!}R$qi2r3MU!wK%ri2s2m!s2%sQ1?Q5P!tc/1!&sL,!sG&!$9Z$8f0O3S73g01WgS74!$aA%gfOf1fJQ!s7$!tr$1fB!s4&HfAf1f:!s4&Af9f1f3f0!tr,t3WM!tX%t!t^,7!$bG,g!t^3g01Y0!vI,p+02iQ5U!#c#2!$9l-!#VW$fW!$?v+5U!$FLJ!$:\/!$?RB!sS0!$?RD!sU0!#tu$75!t$F!#m-$7!&EI%!u8-!s[?!$?P%!$kY$ep+0!~I$2cp!$J['!$E_&OQ76!$Fq,!$KC$!$Fq/iQ1!'$9/~!',F$!tT'!$Df0X!$@U$gQ1}!sM$3!tU$!$l4%Q75!$^>1!$TN7Op!$TS'p!$GJQ1Tfuf7f4f6!'#+3^!%d4,!$[,3!$3=/!#Xl%!%Iy/Q1LO3S77O!',v&5Q5kQ45f]!st6!$3T/!#UC,1nO3O4S78!$Gm%6Q5o!$GcA!$0c/!$<k$79!$GfI5q!zy;!s|0!zyE!sU0!$GM=!sN0!$GM4!$GJ:!s]/!%Dk&!sUJ!$Gy,!vc/3>Q!vD/!vN1O5O4S7:!$T%%7O2S7;!$Gp'33p+032O2fAf8O3S7<!#5f%Bf9O3S7=g01ZBQ1P!sU&5p+034O2S7>fCf:!#V?%3!{l$32f@f1Q!$n,,32O2S7?O!$n,,7?O1S7@O2p-0!%1Z54BQ4CQ4D!%>1&!%>:1!#4R%2S7AQ!%>7$Q4JO2S7B!s`&!s/>!s{,!%?K'HQ7A!sk+!$o`&!%?5&!%>v+Q!%>q,Q4Pf2!$op+!%>]+Of3!s=,!$p1`Q4\g01[L!%:\KQ!$ok\!%:4%!y,$CQ!$q9'!%0<'7D!slH`Q4_O3S7EQ4[Q7C!%0=5!u}V!st%!%;n'!%11B!u{^`Q4\O3S7F!$r;3dQ5AO3S7G!$r3F7O6O7!tmo!t_/7G!$sn%5[O2!tY-c!tA~C!ul07DO7Q5BO7!%4N$!%+%U?!s+$@!s+$Bi2u4__p!#G1$u!~n9!${R$1!$Uc$!$tr%f!$;I$!#];$!s7$1f5!#Y3$!s8+2f6!#YE&!$uS+!%+u$S7H!#90$f!$=r%7!#|d$!#Uj$!sV,!sM%7!#|P$!#W7&!sC0f6!#>i'C!s5&N!#[F$O2!#`e'!#Sn-!#Cq,!%>j@B!s+$uf0Q1CQ65!#6e%5!#8'$CQ64!s81V!s2&p!$4l%37!&t{'!#7V%O1!sX,p!$k&&Kp+02LO!wy%!%-b$FQ5D!#Iz3yQ5z!#J`5{Q5|!s=6}Q5~!#Jw,!#8q+Q7@O3eQ5DQ7>!s<3O9S7J!$[f%!#9L2O4S7!ty$Hf;!#CM+!#;l1!$?N/!$3T$!#Cl$S7Lf:f9!#<J8!s\0!#?U%MO2S7Nf8f7fK!s\&61O2S7Of6Q4=Q11Q!$E^$4!ts%2S7PO!%&g$1Q45fcQ3>Q7M!#A9+Q7PO3g01\!%\]$5fd!#Az5!$=~/!#Az1!tA$OQ1Pf=Q66f0O4i2v1v!|F$vf6!t]&!#=1+Qf0O6!sX&<Q63Q7QO4f0i2w2V!#XW$wi2x2EV!s2$xS7Rf4f0f3f=f;f!vQ$Sf<f;f!ul$TO@i2y3PB!s`%y!#L>,ri2z3MI!#LQ$zi2{4HDR!s4%{!s+$wi2|3FNZ!s3$|!s+$!~L%!#Rp$!sQ%!#SO$s!#F?277Q78Q7:Q7;Q7<Q7=Q7JQ!xv%Gf;Q!xD&!wo+!wd$!u?'Q7SQ7TO@!u$5!ty%!tq1}2F!tp%}!tpAO`i2~3WMa!s}$~i303MU!s3$30i313WM4pB0131i323MU!s3%2i333MI!s3%3i343PB!s3%4i354HDR!s4%5i362V!s2%6i372m!s2%7Obi383WM!t_$38i393MU!s3%9i3:3MI!s3%:i3;3PB!s3%;i3<4HDR!s4%<i3=2V!s2%!#74$1i3>2m!s8%>Odi3?3WM!uo$3?i3@3MU!s3%@i3A3MI!s3%Ai3B3PB!s3%Bi3C4HDR!s4%Ci3D2V!s2%Di3E2m!s2%EO_i3F4HDR1!vF$Fi3G3WM1!sC$Gi3H3MU!s3%Hi3I3MI!s3%Ii3J3PB!s3%Ji3K2V!s2%Ki3L2m!s2%LO\i3M4PRE3!t&$Mi3N4PRE2!s4$Ni3O4PRE!tF%Oi3P3M4!{%$3Pi3Q3M34!s3$Qi3R3M2!si%Ri3S3M1!sh%Si3T3M0!sg%Ti3U2w!sY%Ui3V2w!sX%Vi3W2w!sW%Wi3X2w!sV%Xi3Y3RS!w$%Yi3Z3RS!u,%Zf1f0O2n200100001012!s/$0!#[;$pi3[3_!#[z$3[!sS+1!sS;\3_!#\<$3\!sSE]3_!#\]$3]!sS'1!sS<^3_!#\w$3^!sSE_2_H!sR$_!sR=i3`1!|>%`i3a3Q6R!sX$ai3b3B!s3&b!se+!v=62!t9$c3Q5!sS%ci3d3B!s3&d!s`Ee3Q4!sS%ei3f3B!s3&f!wY?!s`%g3Q3!sS%gi3h3B!s3&h!s`Ei3Q2!sS%ii3j3B!s3&j!s`Ek3Q1!sS%ki3l3B!s3&l!s`Em3Q0!sS%mi3n3B!s3&n!s`Eo2!%Tt$3oi3p2!%U8$3pi3q3SEP!sk$qi3r2P!s2%r!z0Es4FEPL!sT$s!sTEt4PCFE!sT$t!sTEu2!t$&u!sREv2VB!sR$v!sREw2V!uV%w!sREx2A!tR%x!sREy2WF!sR$y!sR?!wO%z2KN!sR$zi3{2KX!s2${i3|3HD!x<%|i3}4P!w]'}i3~3PLO!s3$~i403PR!vg$40i412MI!s2$1i422P!v#$42i431V!s1$3i443AS!sp$44i452A!u'$45i463S!sW&6i473SP!s@%7i483x!#nf$48i493x!#nS$49i4:3x!#nS$4:i4;3x!#nO$4;i4<3x!#nO$4<i4=3x!#<J$4=i4>3x!#<]$4>i4?3x!#nD$4?i4@3x!#<}$4@i4A3x!#=8$4Ai4B3x!#n=$4Bi4C3x!#n6$4Ci4D3x!#n6$4Di4E3x!#n/$4Ei4F3x!#n/$4Fi4G3x!#n$$4Gi4H3x!#n$$4Hi4I3x!#my$4Ii4J3x!#my$4Ji4K3x!#me$4Ki4L3x!#m^$4Li4M2x!tB%Mi4N2x!t4%Ni4O2!%c&$4Oi4P2!%cD$4Pi4Q2!%c^$4Qi4R2!%cx$4Ri4S2!%dH$4Si4T2fc!s2$Ti4U1!yU$4Ui4V1m!s1$Vi4W1!w~%WpB012vi4X1A!s7$Xi4Y2!xC&Yi4Z1Q!s1$Zo").
Qed.
