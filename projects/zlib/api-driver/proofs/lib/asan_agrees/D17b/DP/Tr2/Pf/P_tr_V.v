(*                       (api r2          PLAIN, lps         ): D17b/DP/Tr2/Pf/P_tr_V.v = the r2 walk of the VM frame's head
   (segment P_S06_VOP),                 11-15                      r2 changes: the labels (                 ), V at
   SPF+520, the short-frame string read off band word 20 (SPF+240) instead of an auipc pair, failed := s5 (= 1), the
   r2 loop register file (plregs SPF cfg cfg_len ..., no x26). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP Require Import DPImg F_allocinj RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Tr2.Seg Require Import P_V_stmts.   (* the r2 VM labels *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_P_tr_V () := KReplay.lz_vm "##@NI4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00I47Corelib7Numbers7BinNums1Z00C!t3:5!s{$7Prelude5bvmapK!sp=N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv!up/4Init9Datatypes6option00C46Stdlib5Lists4List2InK!s_;4list!to?1Z!sD/!sd81C99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees3Lib4Exec3evtC:!sfT4D17b2DP5DPImg5psegs!tUZ6MState2MSC!wH@7Z_to_bvC;!t|\3Tr28PSpFrame6P_JOINK!xBC2!uNZ8PropExec7seg_rom!yT25Logic2or!yn4!s@&eq00C!s@76eq_ind!xe[Step<evt_step_genK!{`D1!waAD!wa&_obligation_1K!~g@5Instr5instr03!{f@1K!v=;1!x'D1C!#5JX:fetch_word!~S<4bool00K!sFA2!tPZ8is_ecall!tN=prod00I!w-M!tz>!sr$1!#7cADecodeC:d!s-$_any!z^88!z^%_r!|Hc6v_addi!z;A9bv_signed!#:~Y>!#:~&result00K!sni1C5!#8[%6ZArith6BinInt1Z3add!uKA;bv_un!uM%!~F_D!sk'_!}Y'!tID6!sK'!#=^F4sext!xUc9b_addsext!#5_75False00".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition P_FMT_UNKNOWN : Z := AddrP.a_target_run_39.

Local Ltac unf := unfold plregs, P_FNV_PRIME, P_FNV_BASIS, P_VOP_HEAD, P_JOIN, P_DSL_VNOTE, P_V_SNAP, P_V_ALLOCS, P_V_UNKNOWN, P_V_FETCH, P_V_CHK,
                         P_T_FAIL, P_T_NOTE_FAIL, P_FMT_SHORT, P_FMT_UNKNOWN, P_FMT_ALLOCS, P_VOP_TABLE, P_VH_OFF, P_VH_END in *.

(** ** V after the VM's own bookkeeping steps *)
Definition chk_vmc (v : vmc) : vmc :=          (* n_chk++ *)
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v) (mv_n_ok v) (mv_n_liberr v) (mv_n_skip v) (mv_saw_liberr v) (mv_last_rc v) (mv_n_chk v + 1) (mv_n_fail v)
      (mv_failed v) (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) (mv_digest v) (mv_rng v) (mv_arena v) (mv_live v)
      (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).
Definition fail_vmc (v : vmc) : vmc :=         (* n_fail++, failed := 1 *)
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v) (mv_n_ok v) (mv_n_liberr v) (mv_n_skip v) (mv_saw_liberr v) (mv_last_rc v) (mv_n_chk v) (mv_n_fail v + 1)
      1 (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) (mv_digest v) (mv_rng v) (mv_arena v) (mv_live v)
      (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).

Lemma chk_wf : forall v, vmc_wf v -> mv_n_chk v + 1 < 2^64 -> vmc_wf (chk_vmc v).
Proof. intros v WF B. pose proof (wf_n_chk v WF) as R. unfold zu64 in R. destruct WF; split; cbn; try assumption. unfold zu64. lia. Qed.
Lemma fail_wf : forall v, vmc_wf v -> mv_n_fail v + 1 < 2^64 -> vmc_wf (fail_vmc v).
Proof. intros v WF B. pose proof (wf_n_fail v WF) as R. unfold zu64 in R. destruct WF; split; cbn; try assumption; unfold zu64, zi31; lia. Qed.

(** ** VH, +0x3c8: "if (frame_end == pc) { n_chk++; n_fail++; failed = 1; dsl_vnote(V, "expect short sub=- FAIL\n"); return; }"
    (the note site: ra = +0x3fc whose `j join` is a [tr_J_stub]); else on to the fetch +0x4a8 with x14 = pc, x11 = frame_end *)
Lemma tr_VH : forall (Q : machine_state -> Prop) (SPF cfg cfgl : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> VAT psegs m (SPF + 520) v -> vmc_wf v -> mem_inv psegs m ->
  rw_cells psegs m (SPF + 240) [C8 (Z_to_bv 64 P_FMT_SHORT)] ->
  mv_n_chk v + 1 < 2^64 -> mv_n_fail v + 1 < 2^64 ->
  (* exit 1: the empty frame *)
  (forall (m' : word -> option byte), mv_frame_end v = mv_pc v ->
     VAT psegs m' (SPF + 520) (fail_vmc (chk_vmc v)) -> munch [(SPF + 640, SPF + 660)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x3fc))) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SPF + 520)) (Z_to_bv 64 P_FMT_SHORT) x12 x13 (Z_to_bv 64 (mv_pc v)) x15 x16 x17 x18 x19
                          (Z_to_bv 64 255) x28 x29 x30 x31) F (Z_to_bv 64 P_DSL_VNOTE) fc None m' (seg_rom psegs))) ->
  (* exit 2: operands present: the fetch *)
  (mv_frame_end v <> mv_pc v ->
     evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 255) (Z_to_bv 64 (mv_frame_end v)) x12 x13 (Z_to_bv 64 (mv_pc v)) x15 x16 x17 x18 x19
                          (Z_to_bv 64 255) x28 x29 x30 x31) F (Z_to_bv 64 P_V_FETCH) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 255) x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
                  F (Z_to_bv 64 P_VOP_HEAD) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF MI FS B1 B2 K1 K2. unf.
  pose proof (munch_refl [(SPF + 640, SPF + 660)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_n_chk v WF) as R3. pose proof (wf_n_fail v WF) as R4.
  unfold zu64 in R1, R2, R3, R4.
  vat_open V.
  (* ld pc ; ld frame_end ; bne fe,pc -> fetch *)
  zstep. zstep. zstep.
  destruct (Z.eq_dec (mv_frame_end v) (mv_pc v)) as [EQ|NE].
  2:{ br_t Br. clear Br. apply (K2 NE). }
  br_f Br. clear Br.
  (* ld n_chk ; ld n_fail ; +1 ; +1 ; sd ; sd ; sw failed (s5 = 1) ; addi a0 ; ld a1 (band) ; jal vnote *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  eapply (K1 _ EQ); [unfold fail_vmc, chk_vmc; vat_close; exact V| exact MU| exact WM| exact MI].
Qed.

(** the `j join` stubs after the VM's note sites (short +0x3fc,      end +0x5c0, allocs +0x5e0, fail tail +0x3424) *)
Lemma tr_J_stub : forall (Q : machine_state -> Prop) (a : Z) (R : bvmap 5 word) (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
  In a [(addr! (AddrP.f_target_run + 0x3fc)); (addr! (AddrP.f_target_run + 0x5e0)); (addr! (AddrP.f_target_run + 0x5c0)); (addr! (AddrP.f_target_run + 0x3424))] ->
  evt psegs Q (MS R F (Z_to_bv 64 P_JOIN) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS R F (Z_to_bv 64 a) fc None m (seg_rom psegs)).
Proof.
  ltac2:(KReplay.run1z (kr_t_P_tr_V ()) [] "##_Yp%1p%2p'2g0000S10p-0pB1000g0017S11g001Ug002AS12g002_S13g003DS14g003iS15O1O1S16O1S17g004NS18Q12Q14!s%4!sR&9O1S1:!s2%;!s,%<O1S1=O2S1>Q1>Q!sh&;O1S1?O1S1@Q1=g0051S1A!sD'!sh$O1!u%+5SS1BQ11f4g005jS1CQ!u9$6JS1D!tQ'3!s/4!s2%3!s/-6!tb%E!t-%S1F!s/%!s$1S1GQ!t0$Q!t',!s}24!s>1E!sm7!ss'H!ss=3!s%-!tY:I!sd43!ua7!s;53!w[&O1S1JO1S1K!t/7!sH'Lg006hS1MQ11O1O3S1NO3S1OO3S1PO3O3g007HS1Qg008HS1Rf6g009OS1Sf4f3g00:PS1TQ1<g00;6O2f2g00<EQ1=O1S1Uf1g00<gS1VQ1RO1O7!sx$=oS1Wg00>IS1X!u\$Gf6O3Q!x[%6Q1PO3Q1QQ1Rf8Q1Sf6f5Q!t3$f7O2f4Q1Uf3Q!sy-f1Q!sn+!t0%>cS1Y!s8%!s+$!sr$:Q1Sf8f7!sr&0O2S1Zf6Q1Uf5!su/i201apB0120g00??S1[Q1Rf9f7f6!sb%Q1GO2S1\f5Q1Uf4!sc'g00@HS1]Q1?!x#$!xV/!ws24!x074!sD7!xT5!xQ,O1S1^!xN=!s$/S1_!s95`g00@kS1a!u$$`O2O3S1bg00A^S1cQ1]Q!~`$BJS1dQ1aQ17!uN$_O1O2O3!sF$2!tj'!|r&eO1S1fQ!}V3!u95JO!tv:g!t8$fQ1g!t^%hO2S1i!sx$9O1S1jQ1S!wQ/!|n23!tD1!s;+KO1S1k!tC9O1O2S1l!x=2O7S1mg00BhS1nQ1AQ1@O1S1og00CBS1pQ1@Q1bO2S1qO2!z@$!sA$dS1rQ1RQ1\O2Q1qO3dQ1ng00DfS1sg00EFS1tO2S1u!sZ$!s9$fS1vQ1bO1Q1t!sW%Q1Ag00Ffg00GFS1wQ1!tr$xO1S1yQ1pQ1xg00H2S1zQ!sD$Q1iQ1jO4O2S1{!t^&yg00HRS1|!t&&{O3dg00ICS1}!#6~$IaS1~Q1\g00JhS20!w?$hO2S21O2Q1=Q1Xg00KPS22Q10!{I$LXS23Q10!|\&f0!|Q52Q!sH/Q1l!sI6O3i211b!|v$1S24Q!ta$Q!#3S&M`S25Q1GQ21O2O2Q24Q1nQ!tT&!t,'m!sA$!xv%25g00N=S26!y+$\O2!sa&g00NgS27!ss+6g00P8S28!sO%g00P]S29!uq$<Q1h!#5N%QHS2:Q1\!v1&3O6f2!#3P%9Q1mO3eOBf8f0O6i221H!u?$2f0O1!#4v%7!#4v%W!#4K&Hf8!#5;'8Q1O!#5;'!#4G19O2!#4D5f0!sn,9O3Q!#56%H!#56+<Q1Sf:f9Q1Zf8Q1Uf7!sf/!#5#$Q!#4z$;f9f8!|O'HO2S2;f7Q1Uf6!sY'Q!#4un!~h/e!}9<!s$0S2<!s95=!~y$?Q2=!~y$2>Q!#4T&Q!#4O-!sa$!#4O&f!#3$0!~z2!~o$S2?!t83@!#43%2@!t8%AO2S2BQ!#4'$!vZ$l!vO2O7S2C!}o$o!}U$@Q2>O2S2D!~z'Q!~u%2;O2Q2D!~D$!~`&Q1vQ2>!~[0!~A&Q!~<+!tK$!~<$2E!~<'Q1|!s^%2E!s^$!|O%~Q2;Q!~$%!u,%F!~$'!|M3!yD$f0!yC52!sH0Q1l!sI6!yh&1S2G!}q/Q25Q1HQ2F!}l%G!}l52C!}l0Q!}g%!v5%!s\&7!si+6Q!}]%2;Q!}X+2AO3O3Q2:Q2;!u\&3O6f4!{m&;Q2C!}S%:f0O6!}N49!}1&!}N+If:!}N+:Q1N!}N+!|_,!}N$;O2!|f6!}N,If;!}N,I!}N,>Q1Sf<f;Q1Zf:Q1Uf9!}N<=f;f:!}N'IO2S2Hf9Q1Uf8!}N~!sJ%!}NLI!s95J!}N'J!|<%K!}N:I!}NC3Q!}A5L!}A'L!t'%MO2S2N!}A&!vM$l!vB2O7S2O!}A1KO2S2P!}A3HO2Q2P!}A4K!}ABN!}A+Q!}A0KO1Q2Q!}A1H!}A'!u,$R!}A=<f;f0!y652!sH0Q1l!sI6!}A,S!}A4IQ2R!|c%S!}A6O!}A8!v5$R!}A+!si&!}A+H!}A-M!}A+H!u\&3O6f6!{`&=Q2O!}A%<!}A8;!||&!}A+Lf<!}A+<Q!#K]'!|W4!}F$=O2!|^6!}F,Lf=!}F,L!}F,@Q1Sf>f=Q1Zf<Q1Uf;!}F<?f=f<!}F'LO2S2Tf;Q1Uf:!}FZ!s%A!sY/!#IN/S2U!{}1!sC1V!s95W!}I'W!|D%X!}I:V!}I32UO1S2Y!}''Y!se%ZO2S2[!}'&!v2$l!v#2O7S2\!}'1XO2S2]!}'3TO2Q2]!}'4X!}'B[!}'+^!}'0XO1Q2^!}'1T!}''!u,$_!}'=>f=f0!xs52!sH0Q1l!sI6!}',`!}'4LQ2_!|M%`!}'6\!}'8!v5$_!}'+!si&!}'+T!}'-Z!}'+T!u\&3O6f8!{E&?Q2\!}'%>!}'8=!|f,g00RR!{|4!|k$?O2!|'6f0n010!s#%!t#,n20!s<'2110!s3&!sF?1!sF31!sFU!u-&7Q1Sf5f4!u-&6O2f3Q1Uf2!u-/ei231K!sx$3i243HIN!s3$4i251m!s1$5i262fc!s2$6i271F!s1$7i281R!s1$8!~y%i291Q!s1$9o").
Qed.

(** ** T_fail, +0x3414: "n_fail++; failed = 1" then the join *)
Lemma tr_Tfail : forall (Q : machine_state -> Prop) (SPF cfg cfgl : Z) (v : vmc) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> VAT psegs m (SPF + 520) v -> vmc_wf v -> mem_inv psegs m -> mv_n_fail v + 1 < 2^64 ->
  (forall (m' : word -> option byte),
     VAT psegs m' (SPF + 520) (fail_vmc v) -> munch [(SPF + 648, SPF + 660)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (mv_n_fail v + 1)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 P_JOIN) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 P_T_FAIL) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF MI B K. unf.
  pose proof (munch_refl [(SPF + 648, SPF + 660)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (wf_n_fail v WF) as R4. unfold zu64 in R4.
  vat_open V.
  zstep. zstep. zstep. zstep. zstep.
  eapply K; [unfold fail_vmc; vat_close; exact V| exact MU| exact WM| exact MI].
Qed.

(** ** VD, +0x4a8: "sub = dsl_u8(V)" (pc < frame_end here: the byte is read, pc++), then the dispatch:
    8 -> V_allocs; 0 -> V_snap; otherwise n_chk++ and 1..7 -> the VM sub-op table, else V_unknown *)
Lemma z7_cases : forall z, 1 <= z <= 7 -> z = 1 \/ z = 2 \/ z = 3 \/ z = 4 \/ z = 5 \/ z = 6 \/ z = 7.
Proof. intros z Hz. lia. Qed.

Lemma tr_VD : forall (Q : machine_state -> Prop) (SPF cfg cfgl : Z) (v : vmc) (payload : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x12 x13 x15 x16 x17 x18 x19 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> VAT psegs m (SPF + 520) v -> vmc_wf v -> mem_inv psegs m ->
  u8ro psegs m (mv_prog v) payload -> Z.of_nat (length payload) = mv_prog_len v -> mv_prog v + mv_prog_len v <= SPF ->
  mv_pc v < mv_frame_end v -> mv_frame_end v <= mv_prog_len v -> mv_n_chk v + 1 < 2^64 ->
  let sub := zbyte_at payload (mv_pc v) in
  let v1 := set_pc v (mv_pc v + 1) in
  (* exit A: sub = 8 -> V_allocs *)
  (forall (m' : word -> option byte), sub = 8 ->
     VAT psegs m' (SPF + 520) v1 -> munch [(SPF + 536, SPF + 544); (SPF + 640, SPF + 648)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (mv_prog v)) (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 8) (Z_to_bv 64 (mv_pc v + 1)) (Z_to_bv 64 (mv_pc v))
                          (Z_to_bv 64 8) x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31) F (Z_to_bv 64 P_V_ALLOCS) fc None m' (seg_rom psegs))) ->
  (* exit B: sub = 0 -> V_snap *)
  (forall (m' : word -> option byte), sub = 0 ->
     VAT psegs m' (SPF + 520) v1 -> munch [(SPF + 536, SPF + 544); (SPF + 640, SPF + 648)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (mv_prog v)) (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 0) (Z_to_bv 64 (mv_pc v + 1)) (Z_to_bv 64 (mv_pc v))
                          (Z_to_bv 64 8) x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31) F (Z_to_bv 64 P_V_SNAP) fc None m' (seg_rom psegs))) ->
  (* exit C: sub > 7 (and not 8): V_unknown, n_chk bumped *)
  (forall (m' : word -> option byte) (y16 : word), 9 <= sub ->
     VAT psegs m' (SPF + 520) (chk_vmc v1) -> munch [(SPF + 536, SPF + 544); (SPF + 640, SPF + 648)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (mv_prog v)) (Z_to_bv 64 (mv_frame_end v)) (Z_to_bv 64 sub) (Z_to_bv 64 (mv_pc v + 1)) (Z_to_bv 64 (mv_pc v))
                          (Z_to_bv 64 (sub - 1)) y16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31) F (Z_to_bv 64 P_V_UNKNOWN) fc None m' (seg_rom psegs))) ->
  (* exit D: sub in 1..7: the table, n_chk bumped *)
  (forall (m' : word -> option byte) (y12 y15 y16 : word), 1 <= sub <= 7 ->
     VAT psegs m' (SPF + 520) (chk_vmc v1) -> munch [(SPF + 536, SPF + 544); (SPF + 640, SPF + 648)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
     evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (mv_prog v)) (Z_to_bv 64 (mv_frame_end v)) y12 (Z_to_bv 64 (mv_pc v + 1)) (Z_to_bv 64 (mv_pc v))
                          y15 y16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31) F (Z_to_bv 64 (P_V_ENTRY sub)) fc None m' (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 (mv_frame_end v)) x12 x13 (Z_to_bv 64 (mv_pc v)) x15 x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
                  F (Z_to_bv 64 P_V_FETCH) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF MI PB PL PLO PCFE FEPL BC. cbv zeta. intros KA KB KC KD. unf.
  pose proof (munch_refl [(SPF + 536, SPF + 544); (SPF + 640, SPF + 648)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2. pose proof (wf_n_chk v WF) as R3. pose proof (wf_prog v WF) as R5. pose proof (wf_prog_len v WF) as R6.
  unfold zu64 in R1, R2, R3, R5, R6.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB.
  vat_open V.
  (* bgeu pc,fe (not taken) ; ld prog ; addi pc+1 ; sd pc ; add ; lbu sub *)
  zstep. br_f Br. clear Br.
  zstep. zstep. zstep. zstep.
  destruct (nth_error_in payload (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB & ZB).
  pose proof (u8ro_read psegs _ (mv_prog v) payload (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB ltac:(lia) eq_refl) as RD.
  pose proof (zbyte_at_range payload (mv_pc v)) as BR.
  zstep. cbn beta. rewrite <- ZB.
  (* li 8 ; beq sub,8 -> allocs *)
  zstep. zstep.
  destruct (Z.eq_dec (zbyte_at payload (mv_pc v)) 8) as [E8|N8].
  { br_t Br. clear Br. rewrite E8. eapply (KA _ E8); [unfold set_pc; vat_close; exact V| exact MU| exact WM| exact MI]. }
  br_f Br. clear Br.
  (* bnez sub -> checks *)
  zstep.
  destruct (Z.eq_dec (zbyte_at payload (mv_pc v)) 0) as [E0|N0].
  { br_f Br. clear Br. rewrite E0. eapply (KB _ E0); [unfold set_pc; vat_close; exact V| exact MU| exact WM| exact MI]. }
  br_t Br. clear Br.
  (* +0x5e4: ld n_chk ; addi +1 ; addi sub-1 ; sd n_chk ; li 6 ; bgeu 6,sub-1 -> table *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  destruct (Z.le_gt_cases (zbyte_at payload (mv_pc v)) 7) as [LE7|GT7].
  2:{ br_f Br. clear Br. zstep. replace (zbyte_at payload (mv_pc v) + -1) with (zbyte_at payload (mv_pc v) - 1) by lia.
      eapply KC; [lia| unfold chk_vmc, set_pc; vat_close; exact V| exact MU| exact WM| exact MI]. }
  br_t Br. clear Br.
  (* slli 2 ; auipc ; addi table ; add ; lw ; add ; jr *)
  destruct (z7_cases (zbyte_at payload (mv_pc v)) ltac:(lia)) as [E|[E|[E|[E|[E|[E|E]]]]]];
    (rewrite E; zstep; zstep; zstep; zstep; zstep; zstep; zstep;
     lazymatch type of E with _ = ?kv =>
       let e := eval vm_compute in (P_V_ENTRY kv) in change (Z_to_bv 64 e) with (Z_to_bv 64 (P_V_ENTRY kv)); rewrite E in KD;
       eapply KD; [lia| unfold chk_vmc, set_pc; vat_close; exact V| exact MU| exact WM| exact MI] end).
Qed.

(** the `j T_fail` stubs after the FAIL-only note sites (+0x33c0's ra +0x33c4, +0x1f4c's ra +0x1f50) *)
Lemma tr_F_stub : forall (Q : machine_state -> Prop) (a : Z) (R : bvmap 5 word) (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
  In a [(addr! (AddrP.f_target_run + 0x33c4)); (addr! (AddrP.f_target_run + 0x1f50))] ->
  evt psegs Q (MS R F (Z_to_bv 64 P_T_FAIL) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS R F (Z_to_bv 64 a) fc None m (seg_rom psegs)).
Proof.
  intros Q a R F fc m HIN K. unf.
  destruct HIN as [<-|[<-|[]]]; (zstep; exact K).
Qed.

(** ** V_unknown, +0x1eec: a1 = "expect unknown sub=%u FAIL\n", then the shared FAIL-note block +0x33bc (a0 = &V; jal dsl_vnote, ra +0x33c4) *)
Lemma tr_VU : forall (Q : machine_state -> Prop) (SPF cfg cfgl : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 : word),
  evt psegs Q (MS (plregs SPF cfg cfgl (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x33c4))) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SPF + 520)) (Z_to_bv 64 P_FMT_UNKNOWN) x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
                 F (Z_to_bv 64 P_DSL_VNOTE) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
                  F (Z_to_bv 64 P_V_UNKNOWN) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros K. unf.
  zstep. zstep. zstep. zstep. zstep. exact K.
Qed.

(** "subw" on the schedule count and V's alloc_base (an lw): the %u conversion only reads the low 32 bits *)
Lemma swrap32_mod32 : forall z, bv_swrap 32 z mod 2^32 = z mod 2^32.
Proof.
  intros z. unfold bv_swrap, bv_wrap. change (bv_half_modulus 32) with (2^31). change (bv_modulus 32) with (2^32).
  pose proof (Z.div_mod (z + 2^31) (2^32) ltac:(lia)) as E.
  replace ((z + 2 ^ 31) mod 2 ^ 32 - 2 ^ 31) with (z + (- ((z + 2^31) / 2^32)) * 2^32) by lia.
  apply Z_mod_plus_full.
Qed.
Lemma mod64_mod32 : forall z, (z mod 2^64) mod 2^32 = z mod 2^32.
Proof. intros z. symmetry. apply Znumtheory.Zmod_div_mod; [lia| lia|]. exists (2^32). reflexivity. Qed.
Lemma subw_mod32 : forall n ab, bv_unsigned (Z_to_bv 64 (bv_swrap 32 (n - bv_unsigned (sx32 (Z_to_bv 64 ab))))) mod 2^32 = (n - ab) mod 2^32.
Proof.
  intros n ab. unfold sx32. rewrite !unsigned_lit_wrap. rewrite mod64_mod32, swrap32_mod32.
  rewrite Zminus_mod. rewrite mod64_mod32, swrap32_mod32, mod64_mod32. rewrite <- Zminus_mod. reflexivity.
Qed.

(** ** V_allocs, +0x5c4: "dsl_vnote(V, "allocs n=%u\n", tramp_alloc_count() - V->alloc_base)" (ra +0x5e0, a `j join` stub) *)
Lemma tr_V8 : forall (Q : machine_state -> Prop) (SPF cfg cfgl n : Z) (v : vmc) (bits : word) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 : word),
  AddrP.img_hi <= SPF -> SPF + 1328 <= 2^64 -> VAT psegs m (SPF + 520) v -> vmc_wf v -> mem_inv psegs m ->
  rw_cells psegs m (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 n)] -> 0 <= n < 2^31 ->
  (forall (y12 : word), bv_unsigned y12 mod 2^32 = (n - mv_alloc_base v) mod 2^32 ->
     evt psegs Q (MS (plregs SPF cfg cfgl (Z_to_bv 64 (addr! (AddrP.f_target_run + 0x5e0))) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (SPF + 520)) (Z_to_bv 64 P_FMT_ALLOCS) y12 x13 x14 x15 x16 x17 x18 x19
                          (Z_to_bv 64 255) x28 x29 x30 x31) F (Z_to_bv 64 P_DSL_VNOTE) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cfgl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 (Z_to_bv 64 255) x28 x29 x30 x31)
                  F (Z_to_bv 64 P_V_ALLOCS) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB V WF MI AEF NB K. unf.
  pose proof (wf_alloc_base v WF) as R1. unfold zu32 in R1.
  (* jal tramp_alloc_count *)
  zstep.
  eapply evt_cut; [eapply (aef_alloc_count_spec); [exact AEF| exact NB]|]. cbv beta. intros ms1 ->.
  rewrite (ret_pc_even (addr! (AddrP.f_target_run + 0x5c8))) by (cbn; lia).
  vat_open V.
  (* lw alloc_base ; subw ; auipc ; addi a1 ; addi a0 ; jal vnote *)
  zstep. zstep. zstep. zstep. zstep. zstep.
  eapply K. apply subw_mod32.
Qed.
