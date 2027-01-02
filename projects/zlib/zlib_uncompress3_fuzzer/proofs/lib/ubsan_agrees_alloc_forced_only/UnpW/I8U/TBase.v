(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import RunCtx.  (* a worker (A1) tool *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.IK Require IConj.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.IK.IConj.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.zspec.zmodel Require Import ZIface InflateState InflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import PropExec CatExec CatSim SeqExec StoreOk ShapeAlg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.I8U Require Export Base.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only.IK Require Export ZArr ZArr4 ZRd IDefs IMem ITac ISpecs IGlue.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_TBase () := KReplay.lz_vm "#$6WI89OSSVerify6Proofs4zlibGzlib_uncompress3_fuzzer3libNubsan_agrees_alloc_forced_only6RunCtx!s,&00I9!t1t2IK5IDefs4ictx00C!t1x4ZMem3memI47Corelib4Init9Datatypes4list00!sF=prod!sF/7Numbers7BinNums1Z!u3{6ZCallL7m!sJ$LC:!t3t4UnpW3I8U5TBase7i_frameC56Stdlib6ZArith6BinInt1Z2leK!v#?1!s`<3addC!y\~3c_u!ti@3!sD=8positive02!sKG3!t6@!siH1!yG~lL8disj_all!w7{Conj9elim_treeK!t4~5ctree02!t2~!t2'1!#40}7mem_u64C4ELinuxProcessSemantics?!s<23Run<run_segments!~Z~U:i8u_code_06R_segsC!#9H|rc_inp!t/}5rc_s!t-~5rc_mb!#4x~3c_K!t-~s3kRA!t-~s3kS0!t-~s3kS1!t-~s3kS2!t-~s3kS3!t-~s3kS4!t-~s3kS5!t-~s3kS6!t-~s3kS7!t-~s3kS8!t-~s3kS9!t-~s4kS10!t/~!t/$!}x~fs3c_p!#E_<opp!tK~s9JTAB_ADDR!tQ=su!#98~s3c_n!t-~s6c_cin!#MI25Logic3and00K!sA<!#Fx~lL?!#BF%_!#MI%K!#O\@1I4!wi&9micromega:ZM!s1';!w~%!ts$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#R&<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE!sIF2K!v=A1!sF<6option02!wF<8B!ul&C!yo@CZ!sT$Checker_sound!|A82eq01!x==bool!|{4!sF31I!t$;0!ttA=!tt0C!{G<4fin!#U2y4IMem<!#R,&_sub!#\x~3!#[P%5stdpp9bitvector;definitions2bv!w8/!#UW3N02!v%~7st_rest!#[Q~!#[Q$9wb_bounds!#:e;6of_natC!|=<length!#:$~:STATE_SIZE!#]J=t!{h9or00!#_:~!#_:%st_hole!#QIu7CatExec6wbytes!w/zZStep3w6!#Jsy!#Xn,3!#N6~s6t_last!t1~s7t_flags!t2~s7t_whave!t2~!t2$nex!vJ~fs8t_!~~~!~~&8t_offse!xd~!xd$extra!t2~s7cp_addr!t2~s4t_lc!t/~s4t_d!t/~!t/$lb!u8~!u8$b!yb~s7t_ncode!#5_~6t_nlen!u=~!u=$di!#6k~!t2$shav!#t[<3mul!x{~s4t_nx!t/y4ZMem=!#;[%!#w:$!#R%A2K!#IB?!#R%/2!#N,C5Psatz06!sOK!#Mj<3nat!sEC1!u2N1!#T5?3!#QqE6!sJF5!#QGH5!xl~5zdisj!tzF3!zA~!zA%64!#~U%!t7y!#LG%rm_a!#37~s3c_q!t-~s5t_ci!#6U~s4c_ob!#8i~6t_cou!wL~fs5c_osz!u;~s6t_hold!t1~s6t_bits!#4:?1".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
#[local] Existing Instance fx0.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition ROMHI_T : Z := 139264.     (* [comment removed for export] *)
Definition FR_INF : Z := 256.         (* [comment removed for export] *)
Definition FR_UW : Z := 64.           (* [comment removed for export] *)
Definition FR_IT : Z := 208.          (* [comment removed for export] *)
Definition FR_IF : Z := 160.          (* [comment removed for export] *)
Definition FR_AD : Z := 128.          (* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition L_INFLATE : Z := 86884.   (* [comment removed for export] *)
Definition L_DISP    : Z := 87252.   (* [comment removed for export] *)
Definition L_REDISP  : Z := 88820.   (* a worker 1.4 UBSan: 0x159d8, the trampoline (mv a3; ld a1,136(sp); j disp) *)
Definition L_REDISP_A1 : Z := 91288. (* [comment removed for export] *)
Definition L_BADMSG_A0 : Z := 91272. (* [comment removed for export] *)
Definition L_BADMSG_A5 : Z := 90540. (* [comment removed for export] *)
Definition L_BADMSG_A5B : Z := 90548. (* [comment removed for export] *)
Definition L_BADMSG_A1 : Z := 96064. (* [comment removed for export] *)
Definition L_LEAVE   : Z := 96608.   (* [comment removed for export] *)
Definition L_LEAVE_LD : Z := 96452.  (* [comment removed for export] *)
Definition L_LEAVE_LD2 : Z := 96596. (* [comment removed for export] *)
Definition L_LEAVE_L0 : Z := 96592.  (* [comment removed for export] *)
(* [comment removed for export] *)  (* [comment removed for export] *)
Definition L_RET     : Z := 97100.   (* [comment removed for export] *)
Definition L_RET_S10 : Z := 97096.   (* [comment removed for export] *)
Definition L_NEED_DICT : Z := 96460. (* a worker 1.4 UBSan: 0x177ac, DICTID's Z_NEED_DICT exit (1.4 adds the total_in update) *)
Definition L_MEM     : Z := 96680.   (* [comment removed for export] *)
(* [comment removed for export] *)
Definition L_HEAD : Z := 87304.      (* [comment removed for export] *)
Definition L_DICTID : Z := 87636.    (* [comment removed for export] *)
Definition L_DICT : Z := 88324.      (* [comment removed for export] *)
Definition L_TYPE : Z := 88384.      (* [comment removed for export] *)
Definition L_TYPEDO : Z := 88400.    (* [comment removed for export] *)
Definition L_STORED : Z := 87756.    (* [comment removed for export] *)
Definition L_COPY_ : Z := 88636.     (* [comment removed for export] *)
Definition L_COPY : Z := 88644.      (* [comment removed for export] *)
Definition L_TABLE : Z := 88016.     (* [comment removed for export] *)
Definition L_LENLENS : Z := 87608.   (* [comment removed for export] *)
Definition L_CODELENS : Z := 89408.  (* [comment removed for export] *)
Definition L_LEN_ : Z := 93772.      (* [comment removed for export] *)
Definition L_LEN : Z := 93780.       (* [comment removed for export] *)
Definition L_LENEXT : Z := 87476.    (* [comment removed for export] *)
Definition L_DIST : Z := 94572.      (* [comment removed for export] *)
Definition L_DISTEXT : Z := 87624.   (* [comment removed for export] *)
Definition L_MATCH : Z := 95388.     (* [comment removed for export] *)
Definition L_LIT : Z := 87412.       (* [comment removed for export] *)
Definition L_CHECK : Z := 88120.     (* [comment removed for export] *)
Definition L_LENGTH : Z := 92536.    (* [comment removed for export] *)
Definition L_DONE : Z := 96584.      (* [comment removed for export] *)
(* [comment removed for export] *)
Definition L_UW : Z := 97204.        (* [comment removed for export] *)
Definition L_UW_CALL : Z := 96660.   (* [comment removed for export] *)
Definition L_UW_RET : Z := 96664.    (* [comment removed for export] *)
Definition T_ZW : Z := 97312.        (* [comment removed for export] *)
Definition L_ZB : Z := 97316.        (* [comment removed for export] *)
Definition L_ITABLE : Z := 99192.    (* [comment removed for export] *)
Definition L_IFAST : Z := 103480.    (* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition s_fix (cx : ictx) (Rb : tree Z) (l : list (positive * Z)) : Prop :=
  zget_l Rb l kSP = c_u cx + -256 /\ zget_l Rb l kGP = c_K cx kGP /\ zget_l Rb l kTP = c_K cx kTP /\
  zget_l Rb l kS0 = c_p cx /\ zget_l Rb l kA3 = c_u cx /\ zget_l Rb l kS1 = c_u cx /\
  zget_l Rb l kA1 = 0 /\ zget_l Rb l kRA = 16209.

(* [comment removed for export] *)
Definition s_vars (cx : ictx) (st : ist) (Rb : tree Z) (l : list (positive * Z)) : Prop :=
  zget_l Rb l kS10 = c_q cx + t_cin st /\ zget_l Rb l kS8 = c_n cx - t_cin st /\
  zget_l Rb l kS3 = c_ob cx + t_cout st /\ zget_l Rb l kS4 = t_hold st /\ zget_l Rb l kS2 = t_bits st.

(* [comment removed for export] *)
Definition s_regs_disp (cx : ictx) (st : ist) (Rb : tree Z) (l : list (positive * Z)) : Prop :=
  s_fix cx Rb l /\ s_vars cx st Rb l.
(* [comment removed for export] *)
Definition s_regs_arm (cx : ictx) (st : ist) (Rb : tree Z) (l : list (positive * Z)) : Prop :=
  s_fix cx Rb l /\ s_vars cx st Rb l /\ zget_l Rb l kS11 = -3.
(* [comment removed for export] *)
Definition s_regs_leave (cx : ictx) (st : ist) (rv : Z) (Rb : tree Z) (l : list (positive * Z)) : Prop :=
  zget_l Rb l kSP = c_u cx + -256 /\ zget_l Rb l kGP = c_K cx kGP /\ zget_l Rb l kTP = c_K cx kTP /\
  zget_l Rb l kS0 = c_p cx /\ zget_l Rb l kA3 = c_u cx /\ zget_l Rb l kS1 = c_u cx /\ zget_l Rb l kA1 = 0 /\
  zget_l Rb l kS10 = c_q cx + t_cin st /\ zget_l Rb l kS8 = c_n cx - t_cin st /\
  zget_l Rb l kS3 = c_ob cx + t_cout st /\ zget_l Rb l kS4 = t_hold st /\ zget_l Rb l kS2 = t_bits st /\
  zget_l Rb l kS11 = rv.
(* [comment removed for export] *)
Definition s_regs_leave_ld (cx : ictx) (st : ist) (Rb : tree Z) (l : list (positive * Z)) : Prop :=
  zget_l Rb l kSP = c_u cx + -256 /\ zget_l Rb l kGP = c_K cx kGP /\ zget_l Rb l kTP = c_K cx kTP /\
  zget_l Rb l kS0 = c_p cx /\ zget_l Rb l kA3 = c_u cx /\ zget_l Rb l kS1 = c_u cx /\ zget_l Rb l kA1 = 0 /\
  zget_l Rb l kS10 = c_q cx + t_cin st /\ zget_l Rb l kS8 = c_n cx - t_cin st /\
  zget_l Rb l kS3 = c_ob cx + t_cout st /\ zget_l Rb l kS4 = t_hold st /\ zget_l Rb l kS2 = t_bits st.
(* [comment removed for export] *)
Definition s_regs_leave_ld2 (cx : ictx) (st : ist) (Rb : tree Z) (l : list (positive * Z)) : Prop :=
  zget_l Rb l kSP = c_u cx + -256 /\ zget_l Rb l kGP = c_K cx kGP /\ zget_l Rb l kTP = c_K cx kTP /\
  zget_l Rb l kS0 = c_p cx /\ zget_l Rb l kS1 = c_u cx /\
  zget_l Rb l kS10 = c_q cx + t_cin st /\ zget_l Rb l kS8 = c_n cx - t_cin st /\
  zget_l Rb l kS3 = c_ob cx + t_cout st /\ zget_l Rb l kS4 = t_hold st /\ zget_l Rb l kS2 = t_bits st.
(* [comment removed for export] *)
Definition s_regs_ret (cx : ictx) (rc : Z) (Rb : tree Z) (l : list (positive * Z)) : Prop :=
  zget_l Rb l kSP = c_u cx + -256 /\ zget_l Rb l kGP = c_K cx kGP /\ zget_l Rb l kTP = c_K cx kTP /\
  zget_l Rb l kA0 = rc.
(* [comment removed for export] *)
Definition s_regs_entry (cx : ictx) (Rb : tree Z) (l : list (positive * Z)) : Prop :=
  zget_l Rb l kSP = c_u cx /\ zget_l Rb l kA0 = c_u cx /\ zget_l Rb l kA1 = 0 /\
  zget_l Rb l kRA = c_K cx kRA /\ zget_l Rb l kGP = c_K cx kGP /\ zget_l Rb l kTP = c_K cx kTP /\
  zget_l Rb l kS0 = c_K cx kS0 /\ zget_l Rb l kS1 = c_K cx kS1 /\ zget_l Rb l kS2 = c_K cx kS2 /\
  zget_l Rb l kS3 = c_K cx kS3 /\ zget_l Rb l kS4 = c_K cx kS4 /\ zget_l Rb l kS5 = c_K cx kS5 /\
  zget_l Rb l kS6 = c_K cx kS6 /\ zget_l Rb l kS7 = c_K cx kS7 /\ zget_l Rb l kS8 = c_K cx kS8 /\
  zget_l Rb l kS9 = c_K cx kS9 /\ zget_l Rb l kS10 = c_K cx kS10 /\ zget_l Rb l kS11 = c_K cx kS11.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition i_frame {RCa1 : RunCtx}  (cx : ictx) (M : mem) : Prop :=
  let u := c_u cx in let p := c_p cx in let K := c_K cx in
  mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M (u + -8) (K kRA) /\ mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M (u + -16) (K kS0) /\ mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M (u + -24) (K kS1) /\
  mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M (u + -32) (K kS2) /\ mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M (u + -40) (K kS3) /\ mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M (u + -48) (K kS4) /\
  mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M (u + -56) (K kS5) /\ mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M (u + -64) (K kS6) /\ mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M (u + -72) (K kS7) /\
  mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M (u + -80) (K kS8) /\ mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M (u + -88) (K kS9) /\ mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M (u + -96) (K kS10) /\
  mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M (u + -104) (K kS11) /\
  mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M (u + -120) 0 /\                       (* [comment removed for export] *)
  mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M (u + -128) (p + 168) /\               (* [comment removed for export] *)
  mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M (u + -136) (- (p + 168) + -1) /\      (* [comment removed for export] *)
  mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M (u + -144) (-16180) /\                (* [comment removed for export] *)
  mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M (u + -152) JTAB_ADDR /\               (* [comment removed for export] *)
  mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M (u + -176) 16209 /\                   (* [comment removed for export] *)
  mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M (u + -192) (c_n cx - c_cin0 cx) /\    (* [comment removed for export] *)
  mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M (u + -200) (p + 7160) /\              (* [comment removed for export] *)
  mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M (u + -208) (-5) /\                    (* [comment removed for export] *)
  mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M (u + -216) (p + 160) /\               (* [comment removed for export] *)
  mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M (u + -224) (p + 808) /\               (* [comment removed for export] *)
  mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M (u + -232) (p + 1384) /\              (* [comment removed for export] *)
  mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M (u + -240) (p + 136) /\               (* [comment removed for export] *)
  mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M (u + -248) (p + 140).                 (* [comment removed for export] *)
(* [comment removed for export] *)
Definition s_ret {RCa1 : RunCtx}  (cx : ictx) (st : ist) (M : mem) : Prop := mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M (c_u cx + -184) (t_ret st).
(* [comment removed for export] *)
Definition s_lo {RCa1 : RunCtx}  (cx : ictx) (st : ist) (M : mem) : Prop :=
  mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M (c_u cx + -160) (c_osz cx - t_cout st) /\ mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M (c_u cx + -168) (t_out st).
(* [comment removed for export] *)
Definition s_bk {RCa1 : RunCtx}  (cx : ictx) (st : ist) (M : mem) : Prop :=
  exists c, mem_u32 (run_segments R_segs rc_inp rc_sp rc_mb) M (c_p cx + 7164) c /\ 0 <= c /\
            (t_mode st = LENEXT -> c <= 64) /\ (t_mode st = DIST -> c <= 128).
Lemma s_bk_intro {RCa1 : RunCtx}  : forall cx st M c,
  mem_u32 (run_segments R_segs rc_inp rc_sp rc_mb) M (c_p cx + 7164) c -> 0 <= c ->
  (t_mode st = LENEXT -> c <= 64) -> (t_mode st = DIST -> c <= 128) -> s_bk cx st M.
Proof. intros cx st M c H H0 H1 H2. exists c. split; [exact H | split; [exact H0 | split; assumption]]. Qed.
Lemma s_bk_other {RCa1 : RunCtx}  : forall cx st st' M,
  s_bk cx st M -> t_mode st' <> LENEXT -> t_mode st' <> DIST -> s_bk cx st' M.
Proof.
  intros cx st st' M (c & H & H0 & _ & _) N1 N2. exists c. split; [exact H | split; [exact H0 |]].
  split; intros E; exfalso; [exact (N1 E) | exact (N2 E)].
Qed.
Lemma s_bk_same {RCa1 : RunCtx}  : forall cx st st' M, s_bk cx st M -> t_mode st' = t_mode st -> s_bk cx st' M.
Proof. intros cx st st' M (c & H & H0 & H1 & H2) E. exists c. rewrite E. split; [exact H | split; [exact H0 | split; assumption]]. Qed.
(* [comment removed for export] *)
Lemma s_bk_free {RCa1 : RunCtx}  : forall cx st M,
  mem_wr (run_segments R_segs rc_inp rc_sp rc_mb) M (c_p cx) STATE_SIZE -> 0 <= c_p cx -> c_p cx + STATE_SIZE <= two64 ->
  t_mode st <> LENEXT -> t_mode st <> DIST -> s_bk cx st M.
Proof.
  intros cx st M W Hp0 Hp1 N1 N2. unfold STATE_SIZE in *.
  destruct (mem_wr_u32_exists_R M (c_p cx + 7164) ltac:(eapply mem_wr_sub; [exact W | lia_std | lia_std])) as (c & Hc & Rc).
  exists c. split; [exact Hc | split; [lia_std |]]. split; intros E; exfalso; [exact (N1 E) | exact (N2 E)].
Qed.

(* [comment removed for export] *)
Definition i_frame_ok (cx : ictx) (a k : Z) : Prop :=
  a + k <= c_u cx + -248 \/ c_u cx <= a \/
  (c_u cx + -184 <= a /\ a + k <= c_u cx + -176) \/ (c_u cx + -168 <= a /\ a + k <= c_u cx + -160) \/
  (c_u cx + -160 <= a /\ a + k <= c_u cx + -152) \/ (c_u cx + -112 <= a /\ a + k <= c_u cx + -104).

Lemma i_frame_frame {RCa1 : RunCtx}  : forall cx M a bs,
  i_frame cx M -> 0 <= c_u cx + -1024 -> c_u cx + 208 <= two64 -> 0 <= a -> 0 < Z.of_nat (length bs) -> a + Z.of_nat (length bs) <= two64 ->
  i_frame_ok cx a (Z.of_nat (length bs)) ->
  i_frame cx (wbytes M (w64 a) bs).
Proof.
  intros cx M a bs H Hu1 Hu2 Ha Hl Ha2 D. unfold i_frame, i_frame_ok in *.
  dand H as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17 & A18 & A19 & A20 & A21 & A22 & A23 & A24 & A25 & A26 & A27).
  repeat split; (apply mem_u64_frame; [assumption | unfold zdisj; lia_std]).
Qed.

Lemma i_frame_magreeL {RCa1 : RunCtx}  : forall cx M0 M rs,
  magreeL M0 M rs -> i_frame cx M0 -> 0 <= c_u cx + -1024 -> c_u cx + 208 <= two64 ->
  disj_all (c_u cx + -248) 64 rs -> disj_all (c_u cx + -176) 8 rs -> disj_all (c_u cx + -152) 16 rs ->
  disj_all (c_u cx + -136) 24 rs -> disj_all (c_u cx + -104) 104 rs ->
  i_frame cx M.
Proof.
  ltac2:(KReplay.run1z (kr_t_TBase ()) [] "#&`Kp%1p%2p%3p%4p%5p%6p'2g0000g001Sg0036S10Q10g004US11g0055g005US12Q12O2O1g0063f2f1f0O3g007XS13f5f4f3!s6$9BS14g009^S15g00:<S16g00:YS17f5!sg$<9S18g00<WS19Q!s%=g00=<S1:O1O1S1;O1S1<O1S1=O1S1>O1S1?O1S1@O1!sH%AO1S1BO2O2Q14Q16Q17f6!t@$=aS1C!t%2>?S1D!s4$DQ!t2'EO1S1F!sv'GO1S1HO1S1IO2Q!sg1!s%~!s%`A!u3%!s$~!s$0S1JO2g00>dS1K!w9&7O1Q18!tb-D!s%-!w/&LO1S1MO1S1N!sq,O!w+&!xD$Pf4O3Q!s{+8!s{3!s~+9!s{+Q!sq,R!s,%S!sx&!yM$Tf5!sx/9!tu9!y}$U!uX/V!sk&!z5$Wf6!sk/:!sk6!t;$X!sd'YO1S1Z!yV0!y|$[O1S1\O1S1]f7!sy/;!sy&!z<$^!s_&!s3$_f8!|r$@Jg00B0S1`g00CTS1ag00E8S1bg00F[S1cg00GTS1dg00IBS1ef=!{m$JcS1f!s2&LCS1gf=O1O4S1hf;!tL&<!tL&!u;$iO2S1jg00McS1kf<g00OCS1lO2S1mO4S1nO1Q1`Q1aQ1bQ!sl6!vQ$oO2S1pQ!sg&PcS1qO2S1rO4!sdB!v<$sO2S1t!sd'RCS1uO2S1v!sdD>O1S1wO2S1x!sd'ScS1yO2S1z!sdD!x?+QO1S1{!x:%|O1S1}O2S1~!sy'UCS20O2S21!syG\O1S22O1S23O2S24!sl'VcS25O2S26!tgMLO1S27!tg$28O1S29O2S2:!sy'XCS2;O2S2<!syD?O1S2=O2S2>!sd'YcS2?O2S2@!t_M!|C&S2AO1S2BO2S2C!sv'[CS2DO2S2E!svG|O1S2FO1S2GO2S2H!sl'\cS2IO2S2J!slDRO1S2KO2S2L!sd'^CS2MO2S2N!tRF!wl%OO1S2PO2S2Q!sl'_cS2RO2S2S!slA^O2S2T!s\'aDS2UO2S2V!vnMM!vn'WO1S2XO2S2YQ15!sgD@O1S2ZO2S2[Q16g00beS2\!sE%!#:b-DQ1{O1S2]!#5A'2!u'$_!t0A!t$$`!t$%dES2aQ2_!tH&:O1O2S2b!v~GA!t@%cO2S2d!uo-!#=%'D!s8-N!sS%eO1!s$1S2f!t:AVO2S2gg00dbS2h!sRASO2S2i!vB$D!vE1!s+$!tL7j!u`GO!sR%kO2S2lg00fHS2mg00feS2nf<O1g00hES2of<!v^%p!y:MDQ1[!t,%q!tb'rO2S2sQ16Q!xc:!s%2!|v$t!uR3O1S2uO2S2!#6gDHO1S2wO2S2x!s6$QO1S2y!u:L!tJ,S2zO2S2{!u242F!sE%|O2S2}!t$I28!s{'~O2S30!v/=!vY'!sT$31O2S32!wHO!#7'$!sf'3O2S34!wE>!sZ%!}'+!s^'5O2S3!#8MF2W!sW%7O2S38!t72YO1S39O2S3:!sq%!sn8OO2S3;!tr8DQ!#@I&O1S3<O2S3=O4O1O2!s$Ug00ihS3>!tQ&:Q1jQ1mO4Q!s9/pQ1r!s92tQ1v!s92xQ1z!s92~Q21!s9124Q26!s92:Q2<!s92>Q2@!s92CQ2E!s92HQ2J!s92LQ2N!s92QQ2S!s92TQ2V!s92!#7]$!s90[Q2_!s92`Q2b!s92dQ2f!s92gQ2h!s92iQ2j!s92lQ2p!s92sQ2!vt22xQ2y!s92{Q2}!s9130Q32!s924Q3!w/238Q3:O4!s6,;Q!yO$2!s$Uf7Q1n!so$cQ1dQ1ef>O1Q1f!s,%gf>O1O4f<!{7&=O1Q1oO2Q1kf=Q1qO2!tT&!sc'?!sc%!s,$gf?!sc$=!sc&!sx$s!sc%>Q1u!sc4@!sc%!s,$gf@!sc$>!sc&!sx$w!sc%?Q1y!sc4A!sc%!s,$gfA!sc$?!sc&!sx$}!sc%@Q20!sc4B!sc%!s,$gfB!sc$@!sc&AO1Q23!sc%AQ25!sc4C!sc%!s,$gfC!sc$A!sc&BO1Q29!sc%BQ2;!sc4D!sc%!s,$gfD!sc$B!sc&CO1Q2=!sc%CQ2?!sc4E!sc%!s,$gfE!sc$C!sc&DO1Q2B!sc%DQ2D!sc4F!sc%!s,$gfF!sc$D!sc&EO1Q2G!sc%EQ2I!sc4G!sc%!s,$gfG!sc$E!sc&FO1Q2K!sc%FQ2M!sc4H!sc%!s,$gfH!sc$F!sc&GO1Q2P!sc%GQ2R!sc4I!sc%!s,$gfI!sc$G!sc&!sx$^!sc%HQ2U!sc4J!sc%!s,$gfJ!sc$H!sc&IO1Q2XO2!#3E$!s\/K!s\%!s,$gfK!s\$I!s\&JO1Q2ZO2!#8-%!s5$^!tF4L!sh%!s,$gfL!sh$J!sh&!s}$!sh'a!sn&K!sn'!#Cr,!sz2M!sz%!s,$gfM!sz$!#R5&LO1Q2cO2!#5$$!s\/N!s\%!s,$gfN!s\$L!s\&!sq$VO2!#5K$!s\/O!s\%!s,$gfO!s\$M!s\&!sq$SO2!#5n$!s\/P!s\%!s,$gfP!s\$N!s\&OO1Q2kO2Q2mQ2n!s5%o!t$$!u^3Q!sl%!s,$gfQ!sl$O!sl&PO1Q2r!wD+!s5$!#3^4R!sh%!s,$gfR!sh$P!sh&QO1Q2wO2!#7C$!s\/S!s\%!s,$gfS!s\$Q!s\&RO1Q2z!tF+!s5$|!tF4T!sh%!s,$gfT!sh$R!sh&SO1Q2~!sh+SO1Q3!ur5U!sh%!s,$gfU!sh$S!sh&TO1Q33!sh+!s5$!#4K4V!sh%!s,$gfV!sh$T!sh&UO1Q37!sh+!s5$9!sh4W!sh%!s,$gfW!sh$U!sh&!s}$O!sh+VO1Q3<O2O4g00jCS3?!sp0X!sp%!s,$gfXO1O4S3@!ss+!t0$iO2S3AQ1kfWQ1lO2S3B!#;B'!sR3oO2S3C!sR&qO2S3DO4S3E!sU:sO2S3F!sU&uO2S3GO4S3H!sU:wO2S3I!sU&yO2S3JO4S3K!sU:}O2S3L!sU%20O2S3MO4S3N!sU923O2S3O!sU&5O2S3PO4S3Q!sU:9O2S3R!sU&;O2S3SO4S3T!sU:=O2S3U!sU&?O2S3VO4S3W!sU:BO2S3X!sU&DO2S3YO4S3Z!sU:GO2S3[!sU&IO2S3\O4S3]!sU:KO2S3^!sU&MO2S3_O4S3`!sU:PO2S3a!sU&RO2S3bO4S3c!w>:^O2S3d!sU&UO2S3eO4S3f!t+:XO2S3gQ15O4S3h!sK:ZO2S3i!{;&!s8$!t4$jO4S3k!tV:!sZ$l!sZ$aQ3jO!#TS-3mO4S3n!t<:cO2S3oQ2fO4S3p!t,:VO2S3qQ2hO4S3r!sK:SO2S3sQ2!tw$t!t=:kO2S3u!#6v%!s8$ofW!tu%vO4S3w!s^:rO2S3x!v3/!|R$yO4S3z!sZ:!|R${Q2!sK$|!sK:zO2S3}!t#/|O2S3~O4S40!sZ:~O2S41!sZ-31O2S42O4S43!sZ933O2S44!sZ/5O2S45O4S46!sZ:7O2S47!sZ/9O2S48O4S49!wI7OO2S4:!sW/<O2S4;O4S4!s0$=O2S4>O2S4?O2S4@O2S4AO2S4BO2S4CO2S4DO2S4EO2S4FO2S4GO2S4HO2S4IO2S4JO2S4KO2S4LO2S4MO2S4NO2S4!tI$PO2S4QO2S4RO2S4SO2S4TO2g00j^S4UQ3@fVfUfTQ3AQ3BfSfJQ12g00lKS4Vg00lkS4!u?$1Q4WO1g00mWQ12f!v}$Xg00n5S4YQ1!#tL$nSS4Zg00o7S4[!s;'obS4\g010AS4]Q4]g010aS4^g011AS4_Q!sQ&Q4\Q!sG$Q!sB%eS4`!t[$12PS4aQ12Q1!wh$bg0133S4cg013ZS4d!sL%4=!sI$:O2S4eQ!sW&BO2O3O4g014`S4fO7S4gg015@S4hQ4]O1Q!tO9Q!tJ$Q4bQ4cQ!t0$Q!s{,iO2O3S4iO4Q4fO7O8g015b!sm,^O2S4jg016Df0f2g0176g017PS4kg0180S4lO2g018PQ!s8%jf0f2O2Q4lO3dg019V!ue%f1O3O4S4mi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123!sr$4Q15Q16f0!v3%2S4n!s;,!#<X%4oO2pB1000pB1123f0Q17fXO1f!yT$pi247__arith!t6$4!v6$VQ!y9/Q4XQ!y$&Q4Z!vz9!w9@!w32IO2O3!wL$!s6%!{V$q!wA&S4rQ!x7I!s|%i!sl'TO2S4sO3S4t!t&$!sw'O8Q4jQ4m!w-%!vz%!vq%!vi1!vf$IO!t^'u!#{;%4o!t%$!s<$!vg9!}B$v!v\%g01:5S4wfTQ3dQ1_Q3AQ1TfK!vtC!v]O^!zj%x!u\$!zp'!uZN!{2$y!s3&!y:$z!uQ$!uK/O1S4{!y#I!u1@t!|{-x!u7'_!u7%|!u1QQ4z!wP&6Q4y!sl$S4}!u0'Q!t}'O8O;Q3?Q3EQ4TQ!#5f/CQ3DfSfIQ!{IYgQ!#3g]o!uj%~!zSN!~+2oO2S50!zC1Q4p!}l`!|yQ~Q!|n$51!|nT!|\+50!|\9Q!|O'Q!|J/C!|Je!|4%~!z%O!|&+!w8$2!yx4!t^_!vZ&!{aS5!#56$Q!{V?HQ4S!{V1FQ3GfSfH!{V~!{V<s!{V$53!{V]sO2S54!{V~!{VC53!{V&5!{V^4!{VOF!{Vj!w=+!{VQ!w8$6!{Vq5!{VY6!{VEKQ4R!{V1IQ3JfSfG!{V~!{V<w!{V%7!{V]wO2S58!{V~!{VD7!{V&9!{V^8!{VOI!{Vk7!{VX!w8$:!{Vq9!{VY:!{VENQ4Q!{V1LQ3MfSfF!{V~!{V<}!{V%;!{V]}O2S5<!{V~!{VD;!{V&=!{V^<!{VOL!{Vk;!{VX!w8$>!{Vq=!{VY>!{VEQQ4P!{V1OQ3PfSfE!{V~!{V;23!{V%?!{V\23O2S5@!{V~!{VD?!{V&A!{V^@!{VOO!{Vk?!{VW!w8%B!{VqA!{VYB!{VETQ4O!{V1RQ3SfSfD!{V~!{V<9!{V%C!{V]9O2S5D!{V~!{VDC!{V&E!{V^D!{VOR!{VkC!{VX!w8$F!{VqE!{VYF!{VEWQ4N!{V1UQ3VfSfC!{V~!{V<=!{V%G!{V]=O2S5H!{V~!{VDG!{V&I!{V^H!{VOU!{VkG!{VX!w8$J!{VqI!{VYJ!{VEZQ4M!{V1XQ3YfSfB!{V~!{V<B!{V%K!{V]BO2S5L!{V~!{VDK!{V&M!{V^L!{VOX!{VkK!{VX!w8$N!{VqM!{VYN!{VE]Q4L!{V1[Q3\fSfA!{V~!{V<G!{V%O!{V]GO2S5P!{V~!{VDO!{V&Q!{V^P!{VO[!{VkO!{VX!w8$R!{VqQ!{VYR!{VE`Q4K!{V1^Q3_fSf@!{V~!{V<K!{V%S!{V]KO2S5T!{V~!{VDS!{V&U!{V^T!{VO^!{VkS!{VX!w8$V!{VqU!{VYV!{VEcQ4J!{V1aQ3bfSf?!{V~!{V<P!{V%W!{V]PO2S5X!{V~!{VDW!{V&Y!{V^X!{VOa!{VkW!{VX!w8$Z!{VqY!{VYZ!{VEfQ4I!{V1dQ3efSf>!{V~!{V,x!{@\1^O2S5[!{@~!{@C4x!{@&\!{@^[!{@Od!$+hjx!{@R4y!{6q\!{6X4y!{6EhQ4H!{61gQ15fSf=!{6~!{6,!#7f1X!#7f$]!#7f\XO2S5^!#7f~!#7fB]!{L&_!{L^^!{LIlQ1]!ww$TfL!{L`!wM11Z!wM%`Q4cQ!wS+!z4Jf0!$RB$5a!#8-%!wX$b!{vq_!yS,5`!u+']!u+%c!#8DRb!w3&6Q5a!sl$S5d!|?=kQ4G!|?1iQ3jfSf<Q!|?~!|?;!wp&e!|?]!wr$f!|?~!|?De!|?&g!|?^f!|?Oi!|?d!|%&e!z%O!{w+!w8$h!{wq!vZ$!{aUh!vU%!{V?nQ4F!{V1lQ3mfSf;!{V~!{V+5`!#A#\!w-$i!{@~!{@D`!{@&j!{@^i!{@Ol!{@k`!{@R5a!{6qj!{6Ya!{6EpQ4E!{61oQ2ffSf:!{6~!{6+!#7f2c!#7f$k!#7f\cO2S5l!{L~!{LDk!{L&m!{L^l!{LIqQ1WQ3oQ1TfM!yv_!#A#2V!wM%n!z4$k!#A#TVO2S5o!#8-%!wX$p!{vqm!#A#,n!u+'W!u+%q!|4Sp!#A#+o!sl$S5r!|?=rQ4D!|?1qQ2hfSf9Q!|?~!|?'5n!#8O\!w\$s!|%~!|%Dn!|%&t!|%^s!|%Oq!|%d!{k&n!#8OOoQ5o!{Wq!vP$!{AU!$e=%!{6?tQ4C!{61sQ2jfSf8!{6~!{6+!#4$2S!}z%u!{L]SO2S5v!{L~!{LDu!{L&w!{L^v!{LIsQ1!s+&fN!yv`u!yv$u!#89T!w5$xQ5x!{Vq!vZ$5w!{VSx!vU$S5yQ5y!{Y=wQ4B!{Y1uQ3vfSf7!{Y~!{Y;2k!{Y%z!#A&\kO2S5{!{Y~!{YDz!{Y&|!{Y^{!{YH4:Q1PQ3uQ1TfO!yy_!#4$2O!wM%}!z7$z!{oUOO2S5~!#A&%kO2S60!{yq|!#A&,}!u+'!#r@$61!|7R60!#A&+~!sl$S62!|?=zQ4A!|?1xQ3yfSf6Q!|?~!|?;r!uj%!$i|\2rO2S6!$i|~!$i|B6!$i|%6!$i|]64!|?Ox!|?d!|%%6!$i|O!{w+!w8$!$i|p!vZ%!{aU!$i|%!{V?|Q4@!{V1{Q2yfSf5!{V~!{V<!$i|$6!$i|\2wO2S6!$i|~!$i|B6!$i|%6!$i|]68!{VO{!{Vk7!{VX!w8$!$i|p!vZ%!{VU:!{VD40Q4?!{V1}Q3~fSf4!{V~!{V<z!{V%!$i|\2zO2S6!$i|~!$i|B6!$i|%6!$i|]6<!{VO}!{Vk;!{VX!w8$!$i|p!vZ%!{VU>!{VE3Q4>!{V041Q42fSf3!{V~!{V<~!{V%!$i|]~O2S6!$i|~!$i|B6!$i|%6!$i|]6@!{VN41!{Vk?!{VX!w8$!$i|p!vZ%!{VUB!{VE6Q4=!{V14Q45fSf2!{V~!{V;3!$rT$6!$i|\33O2S6!$i|~!$i|B6!$i|%6!$i|]6D!{VO4!{VkC!{VW!w8%!$i|p!vZ%!{VUF!{VE9Q4<!{V17Q48fSf1!{V~!{V<7!{V%!$i|\37O2S6!$i|~!$i|B6!$i|%6!$i|]6H!{VO7!{VkG!{VX!w8$J!{VqI!{VYJ!{VA!{M0:Q4;fSf0!{M~!{M+5}!{7\1OO2S6K!{7~!{7C5}!{7&L!{7^K!{7O:!{7j!w=+!{7K5~!{,qL!{,X5~!{,@O4!s$Ui253A27!t8$5i263A26!s3$6i273A25!s3$7i283A24!s3$8i293A23!s3$9i2:3A!ty&:i2;3A2!%`X$;i2<3A20!s3$<i2=3A19!s3$=i2>3A18!s3$>i2?3A1!tP%?i2@3A1!tP%@i2A3A1!tP%Ai2B3A1!tP%Bi2C3A1!tP%Ci2D3A1!tP%Di2E3A1!tP%Ei2F3A1!tP%Fi2G2A!tO%Gi2H2A!tN%Hi2I2A!tM%Ii2J2A!tL%Ji2K2A!tK%Ki2L2A!tJ%Li2M2A!tI%Mi2N2A!tH%Ni2O2A!tG%OO4Q13f=f<f:O3ei2P2D!sp%Pi2Q2D!sp%Qi2R2D!sp%Ri2S2D!sp%Si2T2D!sp%Ti2U3Hu!s?%Ui2V3Hu!s@%Vi2W1H!s1$Wi2X2HA!s2$Xi2Y2rs!s2$Yi2Z1M!s1$Zi2[2M!v$%[i2\2cx!s2$\i2]4RCa!sz%]o").
Qed.

Lemma s_lo_magreeL {RCa1 : RunCtx}  : forall cx st M0 M rs,
  magreeL M0 M rs -> s_lo cx st M0 -> 0 <= c_u cx + -1024 -> c_u cx + 208 <= two64 ->
  disj_all (c_u cx + -160) 8 rs -> disj_all (c_u cx + -168) 8 rs -> s_lo cx st M.
Proof.
  intros cx st M0 M rs HA [A B] Hu1 Hu2 D1 D2.
  split; (eapply mem_u64_magreeL; [exact HA | eassumption | lia_std | lia_std
          | first [ solve [eapply (disj_all_sub rs); [exact D1 | lia_std | lia_std]]
                  | solve [eapply (disj_all_sub rs); [exact D2 | lia_std | lia_std]] ] ]).
Qed.
Lemma s_bk_magreeL {RCa1 : RunCtx}  : forall cx st M0 M rs,
  magreeL M0 M rs -> s_bk cx st M0 -> 0 <= c_p cx -> c_p cx + STATE_SIZE <= two64 ->
  disj_all (c_p cx + 7164) 4 rs -> s_bk cx st M.
Proof.
  intros cx st M0 M rs HA (c & A & B) Hp1 Hp2 D. unfold STATE_SIZE in *. exists c. split; [| exact B].
  eapply mem_u32_magreeL; [exact HA | exact A | lia_std | lia_std | exact D].
Qed.

(* [comment removed for export] *)
Definition i_hooks {RCa1 : RunCtx}  (cx : ictx) (M : mem) : Prop :=
  mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M (c_u cx + 64) A_ZCALLOC /\ mem_u64 (run_segments R_segs rc_inp rc_sp rc_mb) M (c_u cx + 72) A_ZCFREE.
Lemma i_hooks_frame {RCa1 : RunCtx}  : forall cx M a bs,
  i_hooks cx M -> 0 <= c_u cx -> c_u cx + 208 <= two64 -> 0 <= a -> 0 < Z.of_nat (length bs) -> a + Z.of_nat (length bs) <= two64 ->
  (a + Z.of_nat (length bs) <= c_u cx + 56 \/ c_u cx + 88 <= a) ->
  i_hooks cx (wbytes M (w64 a) bs).
Proof.
  intros cx M a bs [A B] Hu1 Hu2 Ha Hl Ha2 D. split; (apply mem_u64_frame; [assumption | unfold zdisj; lia_std]).
Qed.
Lemma i_hooks_magreeL {RCa1 : RunCtx}  : forall cx M0 M rs,
  magreeL M0 M rs -> i_hooks cx M0 -> 0 <= c_u cx -> c_u cx + 208 <= two64 -> disj_all (c_u cx + 56) 32 rs -> i_hooks cx M.
Proof.
  intros cx M0 M rs HA [A B] Hu1 Hu2 D.
  split; (eapply mem_u64_magreeL; [exact HA | eassumption | lia_std | lia_std | eapply (disj_all_sub rs); [exact D | lia_std | lia_std]]).
Qed.

(* [comment removed for export] *)
Definition wb_bounds (u p a len : Z) : Prop :=
  0 <= u + -1024 /\ u + 208 <= two64 /\ 0 <= p /\ p + STATE_SIZE <= two64 /\ 0 <= a /\ 0 < len /\ a + len <= two64.
Lemma i_frame_frame1 {RCa1 : RunCtx}  : forall cx M a bs,
  i_frame cx M -> wb_bounds (c_u cx) (c_p cx) a (Z.of_nat (length bs)) -> i_frame_ok cx a (Z.of_nat (length bs)) ->
  i_frame cx (wbytes M (w64 a) bs).
Proof. intros cx M a bs H (B1 & B2 & B3 & B4 & B5 & B6 & B7) D. apply i_frame_frame; assumption. Qed.
Lemma i_hooks_frame1 {RCa1 : RunCtx}  : forall cx M a bs,
  i_hooks cx M -> wb_bounds (c_u cx) (c_p cx) a (Z.of_nat (length bs)) ->
  (a + Z.of_nat (length bs) <= c_u cx + 56 \/ c_u cx + 88 <= a) -> i_hooks cx (wbytes M (w64 a) bs).
Proof. intros cx M a bs H (B1 & B2 & B3 & B4 & B5 & B6 & B7) D. apply i_hooks_frame; try assumption. lia_std. Qed.
Lemma i_cst_frame1 {RCa1 : RunCtx}  : forall cx M a bs,
  i_cst (run_segments R_segs rc_inp rc_sp rc_mb) cx M -> wb_bounds (c_u cx) (c_p cx) a (Z.of_nat (length bs)) ->
  (a + Z.of_nat (length bs) <= c_u cx + 56 \/ c_u cx + 88 <= a) ->
  (a + Z.of_nat (length bs) <= c_p cx \/ (c_p cx + 8 <= a /\ a + Z.of_nat (length bs) <= c_p cx + 16) \/
   (c_p cx + 24 <= a /\ a + Z.of_nat (length bs) <= c_p cx + 56) \/ (c_p cx + 76 <= a /\ a + Z.of_nat (length bs) <= c_p cx + 88) \/
   (c_p cx + 96 <= a /\ a + Z.of_nat (length bs) <= c_p cx + 7160) \/ c_p cx + 7164 <= a) ->
  i_cst (run_segments R_segs rc_inp rc_sp rc_mb) cx (wbytes M (w64 a) bs).
Proof. intros cx M a bs H (B1 & B2 & B3 & B4 & B5 & B6 & B7) D1 D2. apply i_cst_frame; try assumption; [lia_std | split; assumption]. Qed.
(* [comment removed for export] *)
Definition st_hole (p a k : Z) : Prop :=
  (p + 16 <= a /\ a + k <= p + 28) \/ (p + 32 <= a /\ a + k <= p + 76) \/ (p + 88 <= a /\ a + k <= p + 108) \/ p + 168 <= a.
Lemma st_rest_frameH {RCa1 : RunCtx}  : forall cx st M a bs,
  st_rest (run_segments R_segs rc_inp rc_sp rc_mb) cx st M -> wb_bounds (c_u cx) (c_p cx) a (Z.of_nat (length bs)) ->
  (a + Z.of_nat (length bs) <= c_p cx + 12 \/ st_hole (c_p cx) a (Z.of_nat (length bs))) ->
  st_rest (run_segments R_segs rc_inp rc_sp rc_mb) cx st (wbytes M (w64 a) bs).
Proof.
  ltac2:(KReplay.run1z (kr_t_TBase ()) [] "#&AMp%1p%2p%3p%4p%5p'2g0000g001Sg01;]g0036g005US10g004US11g01=?g01=bg00<WS12Q!s%$g00=<S13O1O1S14O1S15!s2%6O1g01>@S17g00F[S18g00GTS19g00IBS1:f5O1g00JcS1;!s2&LCS1<f5O1O4f4f3f2O4g01?cg00:YS1=!sM&beS1>f5O1f2g01AOS1?g01AoS1@Q16f1O2O1O4g00ihS1Ag009BS1Bg009^S1Cg00:<S1DQ1=f!tu$0<9Q!uH'!s%15O1S1EO1S1F!uM%GO1!s/%HO1S1IO2O2Q1AQ1BQ!sv/=aS1J!sp/g00>?S1K!s4$KQ!vO'LO1S1M!sy%!s8%NO2Q!sa1!s%~!s%`H!u,,!s$~!s$+S1O!w1,CQ1>f6O1!wC0!s8$g01BOS1PO2Q!sW0f3O2S1QQ1Ag01D6S1R!sl$?Q!yH%2O2O1S1SO2!st%f3Q!s3%OO2!s$,g01DRS1T!sJ&4!sf,3!sf%UO2!tY&7O1!x6'L!u5%V!sh'lS1W!sI&f4Q1UO3O2Q17Q18Q19Q1:f9O1Q1;!s,%<f9!{s$8f7g01FVS1Xf6g01H8S1Y!{h$4O3O4pB1000f0!v<'!zJ$8O1Q!za6!s~$N!v?3Q1>!t9$!vp1!sR$!vk56O2S1Z!s6$!vf15!u~%[!vf+6Q!s3%!vf0!t]0:!t]<:!t]4:!t]97O2S1\!t]66!t]%]!t]+7Q!s3%!t]-Q!x>+8!s_,7!s_%^O!x>';O1Q!x1%Q!x+%;O1f8Q1^!x+4=!x+%!s,$<f=!x+$<f;Q1Xf:Q1Yf9O1f8!wz4!v%$<!v%<=!v%4=!v%9:!s3&!u~19!uE%_!u~+:Q!s3%O!w[5!t>$>!t>4>!t>9;!t>8:!t>%`!t>+;Q!s3%O!w<5<!s],;!s]%aO!w<'?!w<3?O1f<Q1a!w<4A!w<%!s,$<fA!w<$@f?Q1Xf>Q1Yf=O1f<!|87>f@!ub4A!ub9>!ub8=!u'%b!ub+>Q!s3%O!{U6>fB!t&9?!t&8>!t&%c!t&+?Q!s3%O!vd3@!s[,?!s[%d!vd+C!vd3CO1f@Q1d!vd4E!vd%!s,$<fE!vd$DfCQ1XfBQ1YfAO1f@!zz7>fD!uN9B!uN8A!tq%e!uN+BQ!s3%O!zJ2fC!sf8B!sf%f!sf+CQ!s3%O!v41D!sY,C!sY%g!v4+G!v43GO1fDQ1g!v44I!v4%!s,$<fI!v4$HfGQ1XfFQ1YfEO1fD!yr5fE!u28E!tW%h!u2+FQ!s3%O!up+!sW1F!sW%i!sW+GQ!s3%O!ua/H!sW,G!sW%j!ua+K!ua3KO1fHQ1j!ua4M!ua%!s,$<fM!ua$LfKQ1XfJQ1YfIO1fH!ua1!t{1HO2!|]%!tc$J!s?,I!s?'!u+0K!sG,J!u+%k!u++N!u+3NO1fKQ1kO3O2g00@Jg00B0S1lg00CTS1mg01IXS1n!uF,P!uF%!s,$<fPO1O4S1ofM!t1&O!t1&S1pg01K;S1qfN!sK%rO1Q1lQ1mQ1nQ!sY3!#C#'K!#CT-sO1S1tO1S1uO1S1vO2S1wg01L^S1x!s~%!s{N4O1S1yO1S1z!t,%{O1S1|O2S1}g01NBS1~!s{N!t%+2!t~'20O1S2!#B=&22O1S23O2S24g01OfS25!u&Q!#FF'S26O2S27g01QJS28!smNu!sf%9O1S2:O2S2;g01RoS2<!tZQt!tZ,=O2S2>g01TTS2?!sm1g00E8S2@!vU@KQ1sO!#E^+2AO2S2Bg01V8S2CfOg01W\S2D!t%$2S2E!tu-!t%9GO1S2FO2S2GQ!sh&Y=S2H!sh'I!xBMK!#Kj$2J!tn,KO2S2Lg01Z^S2M!vVP!sm/NO2S2Og01\?S2P!z$TyO1S2Q!su,RO2S2Sg01]`S2T!tdQ!sm-UO2S2Vg01_DS2W!smK{!sc%XO2S2Yg01`gS2Z!yhQz!tR,[O2S2\g01bKS2]!sm,!x];2Q22!s`%^O2S2_!sE$!x=<!~_'2!sX$`!tE'!tK'aO2g01coS2b!sa$4O1S2cg01dLS2d!yX%O2S2eO4!s1%!s$=Q1A!ul%Q1XfMQ1YfLO1fKO3S2fQ1pQ!#5c&!sN,2fQ1wQ!#4{&!s>1}Q!#4>&!s>024Q!#3O&!s>17Q!~x'!s>1;Q!~K'!s>1>Q!}t'Q1A!w0%!s>$BQ2E!s:3GQ2I!sf3LQ!{s'!s>1OQ!{D'!s>1SQ!ze'!s>1VQ!z6'!s>1YQ!yi'!s>1\Q!y:'!to-_Q!wg$!we@fJQ1r!so$!#:l&QO1Q1;!s,%<fQO1O4fN!ya&PO1Q1vO2Q1xfO!tT%!s`-R!s`%!s,$<fR!s`$O!s`&!su$|O2Q1~!#;h$!s`0S!s`%!s,$<fS!s`$P!s`&RO1Q23O2Q25!t\%!s`0T!s`%!s,$<fT!s`$Q!s`&SO1Q26O2Q28!t\%!s`0U!s`%!s,$<fU!s`$R!s`&TO1Q2:O2Q2!t\&!s`0V!s`%!s,$<fV!s`$S!s`&UO1Q2=O2Q2?!t\%!wV$!s`'W!s`%!s,$<fW!s`$T!s`&VO1Q2AO2Q2CfVQ2D!ta$2!sg2X!sg%!s,$<fX!sg$U!sg&WO1Q2F!sg%WQ2H!th$2!u22Y!sg%!s,$<fY!sg$V!sg&XO1Q2KO2Q2M!tj%!s`0Z!s`%!s,$<fZ!s`$W!s`&YO1Q2NO2Q2P!tc%!s`0[!s`%!s,$<f[!s`$X!s`&ZO1Q2RO2Q2T!t\%!s`0\!s`%!s,$<f\!s`$Y!s`&[O1Q2UO2Q2W!t\%!s`0]!s`%!s,$<f]!s`$Z!s`&\O1Q2XO2Q2Z!t\%!s`0^!s`%!s,$<f^!s`$[!s`&]O1Q2[O2Q2]!t\%!wc0_!s`%!s,$<f_!s`$\!s`&^O1Q2!#U@&!s8,aO2Q2bQ2cQ2d!tt$2O2O4g00jCS2g!tf0`!t+%!s,$<f`O1O4S2hQ1Xf]Q1Yf\O1f[O3S2i!t-&!tU$VO2S2jQ1q!u?%!#3;%2hQ!sM1vO2S2kQ1x!sM%S2l!sP;|O2S2mQ1~!sP'n!sP:!#Cl$oQ25!sP'p!sP;6O2S2qQ28!sP'r!sP;:O2S2sQ2!w^&S2t!sP;=O2S2uQ2?!sP'v!#7c%!sP4AO2S2wQ2Cf_Q2D!sU$2S2xO4S2y!sZ;FO2S2z!sZ&H!sZ'{O4S2|!t`;KO2S2}Q2M!t`'~!sP;NO2S30Q2P!sP&31!sP;RO2S3!|J$!sP&3!sP;UO2S34Q2W!sP'5!sP;XO2S36Q2Z!sP'7!sP;[O2S38Q2]!sP'9!vK8^O2S3:!s8$!s;,!{_0^!#?6%3;O4S3<O2S3=O2S3>O2S3?O2S3@O2S3AO2S3BO2S3CO2S3DO2S3EO2S3FO2S3GO2S3HO2S3IO2g01emS3JQ2hf]f\f[Q!{l+f?Q10!s%%g01gVS3Kg00lkS3Lg01h6S3Mg01hbS3N!sI%iKS3O!s1%j4S3PQ!s%1g01jSS3QO1O1S3R!s,%SO1S3TO1O2Q!sm$Q!sh$Q3SO2S3U!s:1RO2!s1'QO2S3VO3O3O3g01k2S3WO2S3XQ3KQ3LQ!s/,M!sj1T!t7,UQ!sh%Q!sa%Y!sX'!s/,g00lKQ3LO1!t8%O3O3S3ZQ11!s;$g01k^!uf$0mWS3[Q10f2O2f1Q!s2%3O2O4S3\g00n5S3]Q10O1g00nSS3^g00o7S3_!s;'obS3`g010AS3aQ3ag010aS3bg01l<S3cQ!sQ&Q3`Q!sG$Q!sB$1AS3d!sB;eS3e!wV%3ZS3f!s1%4=S3g!xE$3O2S3hQ!s4&!#Q@%2S3iO3S3jg0133S3kQ!s_$!sL'K!sL+lg012PS3m!s>$VO2O3S3nO4g014`S3oO7S3pQ!u/<l`S3q!sB7Q!uF9Q!uA$!t['lQ!tF&JQ1EO1S3rO2O3Q3kQ3hO4Q3oO7!snBjQ!uQ,!st+v!u<%s!si&S3tO7!u9:Q!u4jFO1S3u!u4h|!u4%v!u4+w!u4~!u4%!#MA,20!#M/,3x!uHg26!uH%y!uH+z!snD!tr=!#N|+S3{!tm4S3|O7S3}O7S3~O7O7g015@S40Q3aO1Q3^!vNV!uJ%!tW%OO2S41!t;'42Q!t$`!sz%CO2S43g01mDS44Q3i!t,+5!t,`4!v9246!t|a!yN@!wc&9!#Sa147!wi'!vT-8!uMgl!su+9!su,q!|4O46!ugBhQ44!u-,O7S4:!sr<2!tKR!uYGn!}&In!tu2!~t_n!}j'cO2S4;O3S4<!x+0!#48;p!uIB<!zK0!s$-8!s$,g015b!sk,bO2S4=g016Df0f2g0176g017PS4>g0180S4?O2g018PQ!s8%jf0f2O2Q4?O3dg019V!|p%f1O3O4S4@i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__x2!s4$4i254__x3!s4$5Q!#BC&!#kN+0f1O2S4AQ1Df2!#k<%S4B!sG$!#tk%f2Q3rO2f0!#lL$!sR+v!sR%C!#lE%!sT-u!sT6|!sT%D!sT5x!sT526!sT%E!#mg'2Q3{!sN%S4FO2S4GO2S4HO2!sH+1!vs$!#5S$I!#n\$f3O2S4JQ1Q!sJ&6Q47!sK+KQ!#~y%AQ1ZQ1Rf6!#qA%S4L!to,6f7O2S4M!s[&N!sX'!$&M%f8!#O7$4OO2Q1RQ4O!#r--BQ1DQ4O!zh&P!#oj-4MQ!sZ%BQ4Pf6!#[F-!#pq$!s+D123!s+$4!s+$5f0Q1>!#QA$!#ph&\O2O1S4Qf]fAfBfCfGfKfOO9i267__arith!yY$6g01mkS4Rf\!sc,[!sc%SQ2jQ2cO4eO8Q2gQ2lQ3IQ!#I</!#Q[&f>p-!yw+0Q!#F<+Q3\Q!#Ej%!#6L;!}h=!#?<Ng01oLS4T!sB7f5O6Q3tO7S4UQ!#<g$!#82B!#<&D!#;ED!#:pD!#9bD!#95D!#8D~!#8D5s!#8DHs!#8DmsQ!#89$V!#89Ht!u>BV!#89EQ4=Q4@!#7,$!#6y$!#6p$!#6h$!#6`$!#6X$i274__p!#7&$7!{m01TQ!#6N&f3Q4CO2S4WQ!#4i%4IQ!#4N$!#4<'!#4&$!#3n7vO2S4X!#3n%X!#3n4X!#3n%Y!#3n2X!#3n%Y!#3nf!s+$7!$+0-`O1!#8p$]O2S4Z!s9'!#3~3:!#3s$Q4Rf\Q4SQ2k!#3_/nQ3H!#3_0!#]j&f=p-0!#3b~!#3b14U!#L:Q!#3w96O6Q3wO7S4[Q3}!yv%S4\!#3|~!#3|~!#3|~!#3|Gv!#3|Hv!#3|mv!#3|%]!#3|Hw!u>B]!#3|o!#3t$i284__p!sF%8!|83!#4,'4W!#43%4Q4DO2S4^Q4G!~g%S4_!#48P|O2S4`!#48%`!#484`!#48%a!#482!$=o%4a!#48l!s+$8!#4>3u!#4>&bQ!#4A=;S4c!#4D2m!#4D/pQ3G!#4D0!#j^&f<!#4D_!~f~!~f~!~f~!~fM!#ZY13O2O3S4d!~|H4d!~|m4d!~|&e!~|I!sx@j!sj$!u;Je!#3Nu!#3F8!~yR23O2S4f!~y&f!~y5f!~y&g!~y3!$Br%4g!~ysQ!~A5o!~A0rQ3F!~A1!#uO&f;!v,%!#?b~!#?bK4[!#?|h7O6Q!#cd$|!yM'S4h!#4;~!#4;~!#4;~!#4;Gy!#?{Hy!#?{my!#3}%i!#3}Hz!u>Bi!#3S{i294__p!sF%9!|Z6!#@+14^!#@2%5Q4EO2Q4F!~e'S4j!#46P6O2S4k!#46%k!#464k!#46%l!#462k!#46%l!#46r!s+$9!#@73x!#@7$Q!#@7@<S4m!#4t2q!#4t/tQ3E!#4t0!$&s&f:!#4tb!~}~!~}~!~}~!~}M!#@:1:!#@:$!#jTH4!#jTm4n!#3;%o!#@:k!u;Jo!#@:|!#3]:!#33R:O2S4p!#33%p!#334p!#33%q!#332p!#33%q!#33xQ!~S5s!~S0vQ3D!~S1!$5v&f9!~S~!~S~!~S~!~S~!~SA=!~S%r!|>Ir!~Snr!~S&s!~Sl!u;Js!~S~!~Sj=O2S4t!~S&t!~S5t!~S&u!~S3t!~S&u!~S~!~S1u!~S0yQ3Cg0200S4v!~X-wQ2xf8!~T~!~T~!~T~!~T~!~TAA!~T%w!|?Iw!~Tnw!$-},5O1S4xO2S4yO3S4z!~gl!uNJz!~g~!~gjAO2S4{!~g&{!~g5{Q!v_%|!~g3{!~g&|!~g~!~g1wQ4x!~g,|Q3BQ!~b0zQ2{f7!~b~!~b~!~b~!~b~!~bAF!~b%}!|:I}!~bn}Q!~O%~!~Ol!u;J~!~O~!~OjFO2S50!~O%50!~O450!~O%51!~O2!sZ%BQ51!~O~!~O1z!~O0~Q3A!#Ie0!$V{&f6!~S~!~S~!~S~!~S~!~SAK!~S$52!|>H52!~Sm52!#Ie$53!~Sk!u;K3!~S~!~SjKO2S54!~S&4!~S54!#Ie$55!~S34!~S&5!~S~!~S1}!#Ie-31Q3@!~S0!$a~'f5!~S~!~S~!~S~!~S~!~SAN!~S%6!|>I6!~Sn6!~S&7!~Sl!u;J7!~S~!~SjNO2S58!~S&8!~S58!~S&9!~S38!~S&9!~S~!~S030!~S03Q3?!~S1!$m%&f4!~S~!~S~!~S~!~S~!~SAR!~S%:!|>I:!~Sn:!~S&;!~Sl!u;J;!~S~!~SjRO2S5<!~S&<!~S5<!~S&=!~S3<!~S&=!~S~!~S12!~S05Q3>!~S1!$x+&f3!~S~!~S~!~S~!~S~!~SAU!~S%>!|>I>!~Sn>!~S&?!~Sl!u;J?!~S~!~SjUO2S5@!~S&@!~S5@!~S&A!~S3@!~S&A!~S~!~S14!~S07Q3=!~S1!%'/&f2!~S~!~S~!~S~!~S~!~SAX!~S%B!|>IB!~SnB!~S&C!~Sl!u;JC!~S~!~SjXO2S5D!~S&D!~S5D!~S&E!~S3D!~S&E!~S~!~S16!~S09Q3<!~S1!%62&f1!~S~!~S~!~S~!~S~!~SA[!~S%F!|>IF!~SnF!~S&G!~Sl!u;JG!~S~!~Sj[O2S5H!~S&H!~S5H!~S&I!~S3H!~S&I!~S~!~S18!~S+!#wL-3:Q3;f0!~F~!~F~!~F~!~F~!~FA^!~F%J!|1IJ!~FnJ!#wL$5K!~Fl!u;JK!~F~!~Fj^O2S5L!~F&L!~F5L!#wL%M!~F3L!~F&M!~F~!~F1:!#wL&O4!s$?i2:3A1!vF%:i2;3A16!s3$;i2<3A1!vf%<i2=3A1!vy%=i2>3A1!w4%>i2?3A1!wG%?i2@3A1!$y%$@i2A3A10!s3$Ai2B2A9!s2$Bi2C2A!w[%Ci2D2A!tM%Di2E2A!tL%Ei2F2A!tK%Fi2G2A!tJ%Gi2H2A!tI%Hi2I2A!tH%IO4Q17Q1ofOfNQ2fO4ei2J1D!sC$Ji2K2B!t3%Ki2L2B!t3%Lf1f0O2n201100001012!s/$00i2M2H!u1%Mi2N2B!tY%N!sX=!sR'O2B!ty%O!sR'1!sR<P2B!uA%P!s~EQ2B!ua%Q!s~ER2B!wJ%R!s~ES1H!s1$Si2T2bs!s2$Ti2U1a!s1$Ui2V1M!s1$Vi2W2st!s2$Wi2X2cx!s2$Xi2Y4RCa!tA%Yo").
Qed.
Lemma st_at_frameH {RCa1 : RunCtx}  : forall cx st M a bs,
  st_at (run_segments R_segs rc_inp rc_sp rc_mb) cx st M -> wb_bounds (c_u cx) (c_p cx) a (Z.of_nat (length bs)) ->
  (a + Z.of_nat (length bs) <= c_p cx + 8 \/ st_hole (c_p cx) a (Z.of_nat (length bs))) ->
  st_at (run_segments R_segs rc_inp rc_sp rc_mb) cx st (wbytes M (w64 a) bs).
Proof.
  intros cx st M a bs [Hm H] HB D. split.
  - dand HB as (B1 & B2 & B3 & B4 & B5 & B6 & B7). unfold st_hole, STATE_SIZE in *.
    apply mem_u32_frame; [exact Hm | unfold zdisj; lia_std].
  - apply st_rest_frameH; [exact H | exact HB | unfold st_hole in *; lia_std].
Qed.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma strm_at_frameH {RCa1 : RunCtx}  : forall cx st M a bs,
  strm_at (run_segments R_segs rc_inp rc_sp rc_mb) cx st M -> wb_bounds (c_u cx) (c_p cx) a (Z.of_nat (length bs)) ->
  (a + Z.of_nat (length bs) <= c_u cx \/ (c_u cx + 12 <= a /\ a + Z.of_nat (length bs) <= c_u cx + 24) \/ c_u cx + 36 <= a) ->
  (a + Z.of_nat (length bs) <= c_p cx + 96 \/ c_p cx + 108 <= a) -> strm_at (run_segments R_segs rc_inp rc_sp rc_mb) cx st (wbytes M (w64 a) bs).
Proof.
  ltac2:(KReplay.run1z (kr_t_TBase ()) [] "#$k:p%1p%2p%3p'2g0000g001Sg01;]g0036g005US10g004US11g01=?g01=bg00<WS12Q!s%$g00=<S13O1O1S14O1S15!s2%6O1g021YS17g00F[S18g00GTS19g00IBS1:f5O1g00JcS1;!s2&LCS1<f5O1O4f4f3f2O4g01?cg00:YS1=!sM&beS1>f5O1f2g01AOS1?g01AoS1@Q16f1O2O1O4g00ihS1Ag009BS1Bg009^S1Cg00:<S1DQ1=f!tu$0<9Q!uH'!s%1!uC&EO1!s$'S1FO1S1GO2O2Q1AQ1BQ!sp/=aS1H!sj/g00>?S1I!s4$IQ!vI'JO1S1K!sy'L!s,%MO2Q!sd1!s%~!s%`F!v/,!s$~!s$+S1N!w4,CQ1>f6O1!wF0!s8$g01BOS1OO2Q!sW0f3O2S1PQ1Ag01D6S1Q!sl$?Q!yE%2O2O1S1RO2!st%f3Q!s3%NO2!s$,g01DRS1S!sJ&4!sf,3!z,$2S1TQ1=f7!th%S!y307O1!xH'!xh$UO1S1VO2f4!tC&T!sO5!sJ$WO1S1X!tP%!su8!yl%4!vH,Y!s|%!sW%!t|'5!t|,4!t|%!vT&8!sp0W!sk'Z!t>/!sL3IQ!zx'O1S1[O2f5!sU%7Q18Q19Q1:f:O1Q1;!s,%<f:!~/$9f8g01FVS1\f7g01H8S1]f6O1f5O3O4pB1000!s+%f0!xY'!uf$!tN$!}%59O1Q!|C%!y539!y54!sR$!y056!s3&!y$15!y$%^!y$+6Q!s3%!y$0!tZ0:!tZ<:!tZ4:!tZ97O2S1_!t]66!t]%`!t]+7Q!s3%!t]-!xZ,8!s_,7!zX'aQ1=f;!zX7;O1Q!zH$8!t+&a!s?/!z84!s<$Y!sU%!tE19!tE,8!yy0<O1Q!yg3!s:$[O2f9!yP4>!yP%!s,$<f>!yP$=f<Q1\f;Q1]f:O1f9!yF:!tq$<!wP<=!wP4=!wP9:O!y+79!wM%b!wM+:Q!s3%N!y&5!t>$>!t>4>!t>9;!t>8:!t>%c!t>+;Q!s3%N!xc5<!s],;!xc'dQ1=f?!xc7?!xc'<!t&&d!s?/!xc4?!xc'<!tE3=!tE,<!xc0@!xc6@!xc'=!xc4B!xc%!s,$<fB!xc$Af@Q1\f?Q1]f>O1f=!#3'<!t&$!w12A!w19>!w18=!w1%e!w1+>Q!s3%NO!~K5>!tv%!t&5?!t&8>!t&%f!t&+?Q!s3%N!vl3@!s[,?!x3'gQ1=fC!x37C!x3'@!t$&g!s?/!x34C!x3'@!tE3A!tE,@!x30D!x36D!x3'A!x34F!x3%!s,$<fF!x3$EfDQ1\fCQ1]fBO1fA!}p=!t&&!vu5B!vu8A!vu%h!vu+BQ!s3%N!ww1CfC!sf8B!sf%i!sf+CQ!s3%N!v<1D!sY,C!w['jQ1=fG!w[7G!w['D!s~&j!s?/!w[4G!w['D!w[3E!tE,D!w[0H!w[6H!w['E!w[4J!w[%!s,$<fJ!w[$IfHQ1\fGQ1]fFO1fE!|h;fE!vY8E!vY%k!vY+FQ!s3%N!w?+!sW1F!sW%l!sW+GQ!s3%N!ui/H!sW,G!w0'mQ1=fK!w07K!w0'H!s|&m!s?/!w04K!w0'H!w03I!tE,H!tv%n!w3+L!w36L!w3'I!w34N!w3%!s,$<fN!w3$MfLQ1\fKQ1]fJO1fI!w37!vM%n!v>+J!tb,I!xl'!vJ0K!sG,J!vJ'oQ1=!tC$!vJ4N!vJ'K!t0&o!s?/!vJ4N!vJ'K!vJ3L!tE,K!zT0O!vG6O!vG'LO2O2g00@Jg00B0S1pg00CTS1qg00E8S1r!va,Q!va%!s,$<fQO1O4S1sfNQ1=fPO1Q1Dg023<S1tfPO1g024\S1ufO!uy%vO4S1wO1Q1pQ1qg01IXS1xQ!sg%D!sj+HQ15O1S1yO2S1zg00fHS1{g00feS1|!sJ%!sz+}O4!sw'Q1r!sr4XO2S1~!tf%6>S20!tf&7_S21!sj&22!sj/!t^8EO1S23O2S24Q1{g029BS25!sE$!sm,6!tY:>!sm%ZO2S27g02:dS28!s[$!sV$!tB1>!tB+LO1S29O2S2:g02<GS2;!s['!xg%!~,+rQ1sQ1\fNQ1]fMO1fLO3S2<!u7+vO4!sN$xQ1sQ2<Q1zQ1}!s:&r!s:'~Q22!sN224Q26!sN227Q!u3'!sO-:Q!tk+!ti+fKQ1w!sJ$!yT'R!yT%!s,$<fR!}7$O!w0&!yi$yO2Q1{Q1|!s5%ufP!ub$4Q!zB/S!sl%!s,$<fS!sl$P!sl&R!xb&Q1DQ20!s5$21!zf$2!t~&!sl'T!sl%!s,$<fT!sl$Q!sl&SO1Q23!tZ%25!s5%1!t~$!tZ3U!sl%!s,$<fU!sl$R!x6&T!xc&Q28!tt%!tN0V!s`%!s,$<fV!s`$S!s`&UO1Q29O2Q2!to$O4g00jCS2=!tJ0W!sh%!s,$<fW!}B$2>Q1\fTQ1]fSO1fRO3S2?Q1=!t6%DQ1t!s0%u!tz$2S2@!xa+2>Q2?!uw&V!wS&S2A!wV&!s\1BO4S2C!y-&!s_4XO2S2D!wI&V!v[%!s_&EO4S2F!t@:!|o%G!w<&!s_1HO4S2I!t@4>!t@%!|i$JQ28!wI%S2K!t-1!sM%!|[%LQ2;!sM'MO2S2NO2S2OO2S2PO2g0200S2QQ2>fTfSfR!tk+@f5Q10!s%+g01gVS2Rg00lkS2Sg01h6S2Tg01hbS2U!sI%iKS2V!s1%j4S2WQ!s%4g01jSS2XO1O1S2Y!#Tf%2ZO1S2[O1O2Q!sr$Q!sm$Q2!u`$\!s:1YO2!s1'!wA$]O3O3O3g01k2S2^O2Q2RQ2SQ2T!s^1[!t',\Q!s\%Q2^O2S2_!sX'_g00lKQ2SO1O3O3S2`O3S2aQ11!s:$g01k^S2b!sj$b!u^$0mWS2cQ10f4O2f2g02=jQ10!{F$1Q!s@%3O2O4S2dg00n5S2e!sF$g00nSS2fg00o7S2g!s;'obS2hg010AS2iQ2ig010aS2jg01l<S2kQ!sQ&Q2hQ!sG$Q!sB$1AS2l!sB;eS2m!w\%3ZS2n!s1%4=S2o!xK$!zF$pQ!s4&2!#aM$2S2qO3S2rg0133S2s!sF'I!sF+tO4g014`S2uO7S2vQ!tl<l`S2w!sB7Q!u'9Q!t~$Q!ty$Q2tg012PS2x!tN$VO2O3Q2sQ2pO4Q2uO7!skBr!sS$!sq&Q!sl&XO2O3S2y!si&S2z!snD!sh2Y!tV4S2{O7O7S2|g015@S2}Q2iO1Q2f!uqV!u+%!t9%!}i$~!t4'30Q!t$`!sz%CO2S31g01mDS32Q2q!t,+3!t,`31!v2134!t|a!w<%!z9%4O2S35!u8'!#hj-I!#g80!s;+!#iZ&!s$9S36O2S37!x6&!w$,8!u&g!y@+MO2S39!t34:!w-g!t92GO2O3!t0+;!t0,!}4:!s=934!uWBpQ32!uA,O7S3<!sr<0!tKR!ulGt!uY+=!txBt!tx2Q!#46^!w+'yO2S3>O3S3?!xB0!#5W9Q2v!uLB?!|B0!s$-8!s$/g015b!sm,jO2S3@g016Df0f2g0176g017PS3Ag0180S3BO2g018PQ!s8%jf0f2O2Q3BO3dg019V!uE$Cf1O3O4S3Ci204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__x2!s4$4i254__x3!s4$5i264__x4!s4$6Q1!#??+!#O5+0f1O2S3Df2O2S3E!#PE-f2!#P@$0!#O8$3D!s:&XO!sR$F!#Qa'2!#P9$0O2S3G!sC%H!sA&1!uq$1NO2S3I!#RC$f3O2S3JQ1P!sJ&7Q36!sK+K!s;+!#f?'S3L!s;$CQ!#iQ$!t1&M!tw$AQ1_Q1Qf7!#Vy%S3N!u7,7f8O2S3O!sm&P!sX'BQ1Cf9O2Q1Qf9!#WZ-!s\$9!z&&Q!#Sw-3O!sW%BQ3Qf7!#KG+O2!#Tw-!s+D123!s+$4!s+$5!s+$6f0Q1>!#H2$=!s,%!#Sh&SO2O1S3RfTf8f9f:f>fBfJfNO;S3Si277__arith!y0$7g01mkS3TfS!sh,R!sh%U!#H@,4eO8Q2=Q2CQ2Pg01emS3V!#Eb+2AQ2Bf4!yE0!#Bl+Q2dQ!#B'%!#6@;|!#6bB!#<;D!#;VD!#;%D!#9GD!#8\D!#7tD!#7'~!#7'43?!#B]G3?!#7$l3?!#>:,4O1S3WO2S3XO3S3Y!#70H!#BRD!uNKY!#7ZGQ3@Q3C!#6N$!#6B$!#69$!#61$!#6%$!#5y$!#5q53HQ3IQ!#4O$3KQ3LQ!#3q$!#3_$!#3K0Q3QO2Q1QQ!#33%!#3M,Q3QQ!vH%Z!#3N0!sZ&BQ3Z!#3OrQ3S!~h%Q!~c$3UQ2AQ3W!~P,FQ2OQ!#Q/-2DQ2Ef3p-0!~N^!#<n<k!{eNg01oL!s?7f6O6Q!#JI$!#Ia$3[!#3g~!#3g~!#3g~!#3gh!#N['!}lBy!#CimyQ!#C^$\!#3THz!u>B\!#3&wi284__p!#BU$8!|?31SQ!#As&f4Q3FO2Q!#AA&]!#3UM!#?d$XO2S3^!#3_%^!#3_4^!#@/%_!#3_2!$-+%3_!#3_r!s+$8!$&A-WO!#mf%TO2!#@L1!#@=5<S3`!#4H2D!#?r/IQ2NQ!#?m/GQ2Hf2!#4H_!#3/~!#3/~!#3/~!#3/k!#N]023O2O3S3a!#=^Ha!#@-maQ!#?s$b!#?sk!u;Jb!#3ow!#3g8!#3MT23O2S3c!#3M%c!#3M4c!#@-%d!#3M2!$35%3d!#3MxQ!~j5G!#@4/KQ2M!#@40!#k=&f1!~k1`!#@5e!x~E!#W02Z!{Q%e!xg&S3f!#;,G!sf+[!#cK3O7S3g!#4Z~!#4ZL!u@I!#`M5h!tJD=!tJf35Q!#`d5i!#5r~!#5rT!y1+!sSBe!#5\me!#A{%j!#5\G!zqC!sm&!#N#~!#3w&!#\E&!$+i,f2!$+d$0!#Ax$k!#5Q+!sE%6!#[x-lQ1_Q!#ZX'!#[{+m!#BDAZO2S3n!#5u%n!#5u4n!#BD%o!#5u2!$0r%3o!#[Nv!#B8%>!#B$+7!#B$'FfJO;S3p!#6<2J!#B$'!#Aw/!#y{&f!#Ax1!#63N!#4D~!#4DN!#3df!#3+~!#3+V!#Ax29!#9M$q!#3BHq!#3Bmq!#Ax%r!#Axk!u;Jr!#3l~!#3l$!#3D-!#32$!~xC29O2S3s!~x&s!~x5s!#Ao%t!~x3s!~x&t!#Zwt!~S4L!#Ai&O4!s$'i292A!#Dn$9i2:2A!v-%:i2;2A!v@%;i2<2A!vR%<i2=2A!vd%=i2>2A!#R;$>O4Q17Q1sfPfOQ2<O4ei2?2D!sP%?i2@2D!sP%@i2A2B7!s2$Ai2B2B!tL%Bf1f0O2n201100001012!s/$00i2C2H0!sL$Ci2D2B!tr%D!sX=!sR'E2B!u:%E!sR'1!sR<F2B!uZ%F!s~EG2B!uP%G!s~EH2B!up%H!s~EI1H!s1$Ii2J2bs!s2$Ji2K1a!s1$Ki2L1M!s1$Li2M2st!s2$Mi2N2cx!s2$Ni2O4RCa!tA%Oo").
Qed.
(* [comment removed for export] *)
Lemma s_lo_frame {RCa1 : RunCtx}  : forall cx st M a bs,
  s_lo cx st M -> wb_bounds (c_u cx) (c_p cx) a (Z.of_nat (length bs)) ->
  (a + Z.of_nat (length bs) <= c_u cx + -168 \/ (c_u cx + -152 <= a /\ a + Z.of_nat (length bs) <= c_u cx + -144) \/ c_u cx + -152 <= a) ->
  s_lo cx st (wbytes M (w64 a) bs).
Proof.
  intros cx st M a bs [A B] (B1 & B2 & B3 & B4 & B5 & B6 & B7) D.
  split; (apply mem_u64_frame; [assumption | unfold zdisj; lia_std]).
Qed.
Lemma s_bk_frame1 {RCa1 : RunCtx}  : forall cx st M a bs,
  s_bk cx st M -> wb_bounds (c_u cx) (c_p cx) a (Z.of_nat (length bs)) ->
  (a + Z.of_nat (length bs) <= c_p cx + 7164 \/ c_p cx + 7168 <= a) -> s_bk cx st (wbytes M (w64 a) bs).
Proof.
  intros cx st M a bs (c & A & B) (B1 & B2 & B3 & B4 & B5 & B6 & B7) D. unfold STATE_SIZE in *.
  exists c. split; [| exact B]. apply mem_u32_frame; [exact A | unfold zdisj; lia_std].
Qed.
Lemma rom_ok_frame1 : forall M a bs,
  rom_ok M -> (0 <= a /\ a + Z.of_nat (length bs) <= two64) -> zdisj a (Z.of_nat (length bs)) ROM_LO (ROM_HI - ROM_LO) ->
  rom_ok (wbytes M (w64 a) bs).
Proof. intros M a bs H [B1 B2] D. apply rom_ok_frame; assumption. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition s_std {RCa1 : RunCtx}  (cx : ictx) (fin : Z -> Z) (M : mem) : Prop :=
  rom_ok M /\
  mem_wr (run_segments R_segs rc_inp rc_sp rc_mb) M (c_u cx + -1024) 1232 /\      (* [comment removed for export] *)
  mem_wr (run_segments R_segs rc_inp rc_sp rc_mb) M (c_p cx) STATE_SIZE /\
  mem_wr (run_segments R_segs rc_inp rc_sp rc_mb) M (c_ob cx) (c_osz cx) /\
  mem_wr (run_segments R_segs rc_inp rc_sp rc_mb) M (c_w cx) (wsz cx) /\          (* [comment removed for export] *)
  i_frame cx M /\ i_cst (run_segments R_segs rc_inp rc_sp rc_mb) cx M /\ i_hooks cx M /\
  mem_arr 1 (run_segments R_segs rc_inp rc_sp rc_mb) M (c_q cx) (c_n cx) fin.

(* [comment removed for export] *)
Ltac open_std H :=
  dand H as (ROM & Wstk & Wp & Wob & Ww & FRM & CST & HK & Hin).
Ltac close_std := unfold s_std; icx_cbn; split_conj; assumption.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Ltac zbare_refuted :=
  match goal with |- ?G =>
    let X := fresh in
    assert (X : ~ G) by (repeat match goal with K : _ |- _ => clear K end; Zify.zify; xlia zchecker)
  end.
Ltac zlia_chkb := tryif zbare_refuted then fail else zlia.
Ltac zdisj_tac ::= unfold zdisj; zlen_fast; first [ zlia_chkb | zlen_norm; zlia_chkb ].
(* [comment removed for export] *)
(* [comment removed for export] *)
Ltac zwb_x a :=
  first [ lazymatch goal with |- ?G => match goal with W : G |- _ => exact W end end
        | unfold wb_bounds; icx_cbn; cbv [STATE_SIZE]; zlen_norm; zlia ].
Ltac zwb_pre M a bs :=
  try (let W := fresh "ZWBs" in
       lazymatch goal with
       | H : i_frame ?cx M |- _ => assert (W : wb_bounds (c_u cx) (c_p cx) a (Z.of_nat (length bs))) by (unfold wb_bounds; icx_cbn; cbv [STATE_SIZE]; zlen_norm; zlia)
       | H : i_cst _ ?cx M |- _ => assert (W : wb_bounds (c_u cx) (c_p cx) a (Z.of_nat (length bs))) by (unfold wb_bounds; icx_cbn; cbv [STATE_SIZE]; zlen_norm; zlia)
       | H : st_rest _ ?cx _ M |- _ => assert (W : wb_bounds (c_u cx) (c_p cx) a (Z.of_nat (length bs))) by (unfold wb_bounds; icx_cbn; cbv [STATE_SIZE]; zlen_norm; zlia)
       | H : st_at _ ?cx _ M |- _ => assert (W : wb_bounds (c_u cx) (c_p cx) a (Z.of_nat (length bs))) by (unfold wb_bounds; icx_cbn; cbv [STATE_SIZE]; zlen_norm; zlia)
       end).
Ltac zwb_post a := repeat match goal with W : wb_bounds _ _ a (Z.of_nat (length _)) |- _ => clear W end.
Ltac zmem_transport_loop_TBase M a bs :=
  repeat match goal with
  | H : i_frame ?cx M |- _ =>
      first [ apply (i_frame_frame1 cx M a bs) in H;
              [| zwb_x a | unfold i_frame_ok; icx_cbn; zlen_norm; zlia_chkb ]
            | idtac "WARNING: i_frame dropped at store" a; clear H ]
  | H : i_cst ?segs ?cx M |- _ =>
      first [ apply (i_cst_frame1 cx M a bs) in H;
              [| zwb_x a | icx_cbn; zlen_norm; zlia_chkb | icx_cbn; zlen_norm; zlia_chkb ]
            | idtac "WARNING: i_cst dropped at store" a; clear H ]
  | H : i_hooks ?cx M |- _ =>
      first [ apply (i_hooks_frame1 cx M a bs) in H;
              [| zwb_x a | icx_cbn; zlen_norm; zlia_chkb ]
            | idtac "WARNING: i_hooks dropped at store" a; clear H ]
  | H : st_at ?segs ?cx ?st M |- _ =>
      first [ apply (st_at_frameH cx st M a bs) in H;
              [| zwb_x a | unfold st_hole; icx_cbn; zlen_norm; zlia_chkb ]
            | idtac "NOTE: st_at dropped at store (open it before writing state fields)" a; clear H ]
  | H : st_rest ?segs ?cx ?st M |- _ =>
      first [ apply (st_rest_frameH cx st M a bs) in H;
              [| zwb_x a | unfold st_hole; icx_cbn; zlen_norm; zlia_chkb ]
            | idtac "NOTE: st_rest dropped at store (open it before writing state fields other than mode)" a; clear H ]
  | H : strm_at ?segs ?cx ?st M |- _ =>
      first [ apply (strm_at_frameH cx st M a bs) in H;
              [| zwb_x a | icx_cbn; zlen_norm; zlia_chkb | icx_cbn; zlen_norm; zlia_chkb ]
            | idtac "NOTE: strm_at dropped at store" a; clear H ]
  | H : s_ret ?cx ?st M |- _ =>
      first [ unfold s_ret in H; apply (mem_u64_frame _ M a bs) in H; [|icx_cbn; zdisj_tac]; change (s_ret cx st (wbytes M (w64 a) bs)) in H
            | idtac "NOTE: s_ret dropped at store" a; clear H ]
  | H : s_lo ?cx ?st M |- _ =>
      first [ apply (s_lo_frame cx st M a bs) in H; [| zwb_x a | icx_cbn; zlen_norm; zlia_chkb ]
            | idtac "NOTE: s_lo dropped at store (open it before writing left/out)" a; clear H ]
  | H : s_bk ?cx ?st M |- _ =>
      first [ apply (s_bk_frame1 cx st M a bs) in H; [| zwb_x a | icx_cbn; zlen_norm; zlia_chkb ]
            | idtac "NOTE: s_bk dropped at store (the back cell p+7164 was written: re-establish it with s_bk_intro)" a; clear H ]
  | H : mem_arr ?k ?segs M ?base ?n ?f |- _ =>
      first [ apply (mem_arr_frame segs k M base n f a bs) in H; [|unfold zdisj; zlen_norm; zlia_chkb]
            | idtac "WARNING: mem_arr fact dropped at store" a base; clear H ]
  | H : mem_u64 ?segs M ?a' ?e |- _ =>
      zrng_ensure a' 8;
      first [ apply (mem_u64_frame segs M a bs a' e) in H; [|zdisj_x zdisj_tac] | clear H ]
  | H : mem_u32 ?segs M ?a' ?e |- _ =>
      zrng_ensure a' 4;
      first [ apply (mem_u32_frame segs M a bs a' e) in H; [|zdisj_x zdisj_tac] | clear H ]
  | H : mem_u16 ?segs M ?a' ?e |- _ =>
      zrng_ensure a' 2;
      first [ apply (mem_u16_frame segs M a bs a' e) in H; [|zdisj_x zdisj_tac] | clear H ]
  | H : mem_u8 ?segs M ?a' ?e |- _ =>
      zrng_ensure a' 1;
      first [ apply (mem_u8_frame segs M a bs a' e) in H; [|zdisj_x zdisj_tac] | clear H ]
  | H : mem_is ?segs M ?a' ?bs' |- _ =>
      zrng_ensure a' (Z.of_nat (length bs'));
      first [ apply (mem_is_frame segs M a bs a' bs') in H; [|zdisj_x zdisj_tac] | clear H ]
  | H : mem_zero ?segs M ?a' ?len |- _ =>
      first [ apply (mem_zero_frame segs M a bs a' len) in H; [|zdisj_tac]
            | let H1 := fresh "Zl" in let H2 := fresh "Zh" in
              destruct (mem_zero_split_store segs M a bs a' len H ltac:(zlia) ltac:(zlen_norm; zlia) ltac:(zlia) ltac:(zlia) ltac:(zlen_norm; zlia)) as [H1 H2];
              clear H;
              rewrite ?length_app, ?repeat_length, ?length_map, ?length_Z_to_le_bytes', ?Nat2Z.inj_add in H2;
              cbn [length] in H1, H2; znat_lits_in H1; znat_lits_in H2; zfold_in H1; zfold_in H2;
              znorm_zero_len H1; znorm_zero_len H2;
              try (lazymatch type of H1 with mem_zero _ _ _ ?z => lazymatch z with 0 => clear H1 end end);
              try (lazymatch type of H2 with mem_zero _ _ _ ?z => lazymatch z with 0 => clear H2 end end)
            | clear H ]
  | H : mem_wr ?segs M ?a' ?len |- _ =>
      apply (mem_wr_frame segs M a bs a' len) in H
  | H : rom_ok M |- _ =>
      first [ apply (rom_ok_frame1 M a bs) in H; [| zlen_norm; zlia | unfold ROM_LO, ROM_HI; zdisj_tac]
            | idtac "WARNING: rom_ok dropped at store" a; clear H ]
  | H : framed ?Fr M, HS : wb_stable ?Fr ?lo ?hi |- _ =>
      first [ apply (HS M a bs) in H; [|zlia|zlen_norm; zlia]
            | idtac "WARNING: framed fact dropped at store" a; clear H ]
  | H : framed ?Fr M, HS : wb_stable2 ?Fr _ _ _ _ |- _ =>
      first [ apply (HS M a bs) in H; [|zlen_norm; zlia]
            | idtac "WARNING: framed2 fact dropped at store" a; clear H ]
  | H : framed ?Fr M, HS : wb_stableL ?Fr _ |- _ =>
      first [ apply (HS M a bs) in H; [|zlen_norm; in_some_tac]
            | idtac "WARNING: framedL fact dropped at store" a; clear H ]
  | H : rdn ?segs M _ _ = Some _ |- _ => clear H
  end.
(* [comment removed for export] *)
Ltac zmem_transport M a bs ::=
  zwb_pre M a bs; zxfer_pre a bs;
  zmem_transport_loop_TBase M a bs;
  zxfer_post a; zwb_post a.

(* [comment removed for export] *)
Ltac zreattachL_extra HA Mo Mn ::=
  try match goal with
  | H : rom_ok Mo |- _ =>
      first [ let H' := fresh in
              pose proof (rom_ok_magreeL Mo Mn _ H HA ltac:(unfold ROM_LO, ROM_HI; disj_all_tac)) as H';
              clear H; rename H' into H
            | idtac "zreattachL: dropped rom_ok"; clear H ]
  end;
  try match goal with
  | H : i_frame ?cx Mo |- _ =>
      first [ apply (i_frame_magreeL cx Mo Mn _ HA) in H; [| icx_cbn; zlia | icx_cbn; zlia | icx_cbn; disj_all_tac | icx_cbn; disj_all_tac | icx_cbn; disj_all_tac | icx_cbn; disj_all_tac | icx_cbn; disj_all_tac ]
            | idtac "zreattachL: dropped i_frame"; clear H ]
  end;
  try match goal with
  | H : i_cst ?segs ?cx Mo |- _ =>
      first [ apply (i_cst_magreeL segs cx Mo Mn _ HA) in H;
              [| icx_cbn; zlia | icx_cbn; zlia | icx_cbn; zlia | icx_cbn; cbv [STATE_SIZE]; zlia
               | icx_cbn; disj_all_tac | icx_cbn; disj_all_tac | icx_cbn; disj_all_tac | icx_cbn; disj_all_tac | icx_cbn; disj_all_tac | icx_cbn; disj_all_tac ]
            | idtac "zreattachL: dropped i_cst"; clear H ]
  end;
  try match goal with
  | H : i_hooks ?cx Mo |- _ =>
      first [ apply (i_hooks_magreeL cx Mo Mn _ HA) in H; [| icx_cbn; zlia | icx_cbn; zlia | icx_cbn; disj_all_tac ]
            | idtac "zreattachL: dropped i_hooks"; clear H ]
  end;
  try match goal with
  | H : st_at ?segs ?cx ?st Mo |- _ =>
      first [ apply (st_at_magreeL segs cx st Mo Mn _ HA) in H; [| icx_cbn; zlia | icx_cbn; cbv [STATE_SIZE]; zlia | icx_cbn; disj_all_tac ]
            | idtac "zreattachL: dropped st_at"; clear H ]
  end;
  try match goal with
  | H : st_rest ?segs ?cx ?st Mo |- _ =>
      first [ apply (st_rest_magreeL segs cx st Mo Mn _ HA) in H; [| icx_cbn; zlia | icx_cbn; cbv [STATE_SIZE]; zlia | icx_cbn; disj_all_tac ]
            | idtac "zreattachL: dropped st_rest"; clear H ]
  end;
  try match goal with
  | H : strm_at ?segs ?cx ?st Mo |- _ =>
      first [ apply (strm_at_magreeL segs cx st Mo Mn _ HA) in H;
              [| icx_cbn; zlia | icx_cbn; zlia | icx_cbn; zlia | icx_cbn; cbv [STATE_SIZE]; zlia | icx_cbn; disj_all_tac | icx_cbn; disj_all_tac ]
            | idtac "zreattachL: dropped strm_at"; clear H ]
  end;
  try match goal with
  | H : s_ret ?cx ?st Mo |- _ =>
      first [ unfold s_ret in H; apply (mem_u64_magreeL1 _ Mo Mn _ _ _ HA) in H; [|solve [icx_cbn; zsideL]]; change (s_ret cx st Mn) in H
            | idtac "zreattachL: dropped s_ret"; clear H ]
  end;
  try match goal with
  | H : s_lo ?cx ?st Mo |- _ =>
      first [ apply (s_lo_magreeL cx st Mo Mn _ HA) in H; [| icx_cbn; zlia | icx_cbn; zlia | icx_cbn; disj_all_tac | icx_cbn; disj_all_tac ]
            | idtac "zreattachL: dropped s_lo"; clear H ]
  end;
  try match goal with
  | H : s_bk ?cx ?st Mo |- _ =>
      first [ apply (s_bk_magreeL cx st Mo Mn _ HA) in H; [| icx_cbn; zlia | icx_cbn; cbv [STATE_SIZE]; zlia | icx_cbn; disj_all_tac ]
            | idtac "zreattachL: dropped s_bk (callee footprint covers p+7164)"; clear H ]
  end;
  repeat match goal with
  | H : mem_arr ?k ?segs Mo ?base ?n ?f |- _ =>
      first [ apply (mem_arr_magreeL segs k Mo Mn _ base n f HA) in H; [| disj_all_tac ]
            | idtac "zreattachL: dropped mem_arr at" base; clear H ]
  end.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Ltac open_cx CX :=
  let CXl := fresh "CXl" in
  dand CX as (CXl & AL & SEP);
  unfold ctx_lin in CXl; icx_cbn; cbv [FRA STATE_SIZE WIN_SIZE ROM_LO_ALL ROMHI_T] in CXl; destr_conj CXl.

(* [comment removed for export] *)
Ltac disj_all_tac ::= solve [ cbv [N_LENS N_CODES N_WORK STATE_SIZE WIN_SIZE ZS_SIZE FRA]; zconj_norm; repeat split; first [ exact I | zlia ] ].

(* [comment removed for export] *)
Ltac zkeysb := zkeys; cbv [ROMHI_T FR_INF FR_UW FR_IT FR_IF FR_AD] in *.

(* [comment removed for export] *)
Ltac zgetl_nil := repeat match goal with H : zget_l ?R [] ?k = _ |- _ => cbv beta iota delta [zget_l alookup] in H end.

(* [comment removed for export] *)
Ltac fp_cbv_in H := unfold fp_loop, fp_win, fp_lib in H; icx_cbn; cbv [FRA ZS_OFF ZS_SIZE STATE_SIZE WIN_SIZE] in H.
Ltac fp_frame_init fp M :=
  pose proof (mpostL_stable (run_segments R_segs rc_inp rc_sp rc_mb) M fp ltac:(unfold fp_loop, fp_win, fp_lib; icx_cbn; cbv [FRA ZS_OFF ZS_SIZE STATE_SIZE WIN_SIZE]; ranges_ok_tac)) as HST;
  assert (HAG : framed (fun X => mpostL (run_segments R_segs rc_inp rc_sp rc_mb) M X fp) M) by (apply mpostL_refl);
  fp_cbv_in HST; fp_cbv_in HAG.
(* [comment removed for export] *)
Ltac fp_frame_from HP0 :=
  lazymatch type of HP0 with mpostL ?segs ?M0 ?M ?fp =>
    let HST := fresh "HST" in let HAG := fresh "HAG" in
    pose proof (mpostL_stable segs M0 fp ltac:(unfold fp_loop, fp_win, fp_lib; icx_cbn; cbv [FRA ZS_OFF ZS_SIZE STATE_SIZE WIN_SIZE]; ranges_ok_tac)) as HST;
    change (framed (fun X => mpostL segs M0 X fp) M) in HP0; rename HP0 into HAG;
    fp_cbv_in HST; fp_cbv_in HAG
  end.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section K.
Context {RCa1 : RunCtx}.  (* a worker (A1) tool *)
Variables (cx : ictx) (fin : Z -> Z) (MD : Model) (T : TSet) (M0 : mem).

(* [comment removed for export] *)
Definition k_mem (st : ist) (lf cf : Z -> Z) (M : mem) : Prop :=
  s_std cx fin M /\ st_at (run_segments R_segs rc_inp rc_sp rc_mb) cx st M /\ s_ret cx st M /\ s_lo cx st M /\
  mem_arr 2 (run_segments R_segs rc_inp rc_sp rc_mb) M (c_p cx + 168) N_LENS lf /\ mem_arr 4 (run_segments R_segs rc_inp rc_sp rc_mb) M (c_p cx + 1384) N_CODES cf /\
  mpostL (run_segments R_segs rc_inp rc_sp rc_mb) M0 M (fp_loop cx) /\
  s_bk cx st M.   (* [comment removed for export] *)

(* [comment removed for export] *)
Definition KDISP (B : Z) : Prop :=
  forall (R : tree Z) (M : mem) (st : ist) (lf cf : Z -> Z),
    sinv cx st lf cf -> meas cx st < B -> s_regs_disp cx st R [] -> k_mem st lf cf M ->
    realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) L_DISP (zupd R []) M MD) T.
(* [comment removed for export] *)
Definition s_regs_redisp (st : ist) (R : tree Z) : Prop :=
  zget R kSP = c_u cx + -256 /\ zget R kGP = c_K cx kGP /\ zget R kTP = c_K cx kTP /\
  zget R kS0 = c_p cx /\ zget R kS1 = c_u cx /\ zget R kRA = 16209 /\
  zget R kS10 = c_q cx + t_cin st /\ zget R kS8 = c_n cx - t_cin st /\
  zget R kS3 = c_ob cx + t_cout st /\ zget R kS4 = t_hold st /\ zget R kS2 = t_bits st.
Definition KREDISP (B : Z) : Prop :=
  forall (R : tree Z) (M : mem) (st : ist) (lf cf : Z -> Z),
    sinv cx st lf cf -> meas cx st < B -> s_regs_redisp st R -> k_mem st lf cf M ->
    realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) L_REDISP (zupd R []) M MD) T.
(* [comment removed for export] *)
Definition KREDISP_A1 (B : Z) : Prop :=
  forall (R : tree Z) (M : mem) (st : ist) (lf cf : Z -> Z),
    sinv cx st lf cf -> meas cx st < B -> s_regs_redisp st R -> zget R kA3 = c_u cx -> k_mem st lf cf M ->
    realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) L_REDISP_A1 (zupd R []) M MD) T.
(* [comment removed for export] *)
Definition bad_of (st : ist) : ist :=
  IST BAD (t_last st) (t_flags st) (t_cin st) (t_cout st) (t_hold st) (t_bits st) (t_out st) (t_ret st)
      (t_length st) (t_offset st) (t_extra st) (t_lc st) (t_dc st) (t_lb st) (t_db st)
      (t_ncode st) (t_nlen st) (t_ndist st) (t_shave st) (t_nx st) (t_whave st) (t_wnext st).
(* [comment removed for export] *)
Definition KBADMSG_A0 (B : Z) : Prop :=
  forall (R : tree Z) (M : mem) (st : ist) (lf cf : Z -> Z),
    sinv cx (bad_of st) lf cf -> meas cx (bad_of st) < B ->
    zget R kSP = c_u cx + -256 -> zget R kGP = c_K cx kGP -> zget R kTP = c_K cx kTP ->
    zget R kS0 = c_p cx -> zget R kS1 = c_u cx ->
    zget R kS10 = c_q cx + t_cin st -> zget R kS8 = c_n cx - t_cin st ->
    zget R kS3 = c_ob cx + t_cout st -> zget R kS4 = t_hold st -> zget R kS2 = t_bits st ->
    0 <= zget R kA0 < two64 -> k_mem st lf cf M ->
    realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) L_BADMSG_A0 (zupd R []) M MD) T.
(* [comment removed for export] *)
Definition KBADMSG_A5 (B : Z) : Prop :=
  forall (R : tree Z) (M : mem) (st : ist) (lf cf : Z -> Z),
    sinv cx (bad_of st) lf cf -> meas cx (bad_of st) < B ->
    s_fix cx R [] -> zget R kA4 = c_q cx + t_cin st -> zget R kA2 = c_n cx - t_cin st ->
    zget R kS3 = c_ob cx + t_cout st -> zget R kS4 = t_hold st -> zget R kS2 = t_bits st ->
    0 <= zget R kA5 < two64 -> k_mem st lf cf M ->
    realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) L_BADMSG_A5 (zupd R []) M MD) T.
(* [comment removed for export] *)
Definition KBADMSG_A5B (B : Z) : Prop :=
  forall (R : tree Z) (M : mem) (st : ist) (lf cf : Z -> Z),
    sinv cx st lf cf -> meas cx st < B ->
    s_fix cx R [] -> zget R kA4 = c_q cx + t_cin st -> zget R kA2 = c_n cx - t_cin st ->
    zget R kS3 = c_ob cx + t_cout st -> zget R kS4 = t_hold st -> zget R kS2 = t_bits st ->
    k_mem st lf cf M ->
    realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) L_BADMSG_A5B (zupd R []) M MD) T.
(* [comment removed for export] *)
Definition KBADMSG_A1 (B : Z) : Prop :=
  forall (R : tree Z) (M : mem) (st : ist) (lf cf : Z -> Z),
    sinv cx (bad_of st) lf cf -> meas cx (bad_of st) < B ->
    zget R kSP = c_u cx + -256 -> zget R kGP = c_K cx kGP -> zget R kTP = c_K cx kTP ->
    zget R kS0 = c_p cx -> zget R kS1 = c_u cx -> zget R kRA = 16209 ->
    zget R kA7 = c_q cx + t_cin st -> zget R kS8 = c_n cx - t_cin st ->
    zget R kS3 = c_ob cx + t_cout st -> zget R kS4 = t_hold st -> zget R kS2 = t_bits st ->
    0 <= zget R kA1 < two64 -> k_mem st lf cf M ->
    realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) L_BADMSG_A1 (zupd R []) M MD) T.

(* [comment removed for export] *)
Definition KLEAVE : Prop :=
  forall (R : tree Z) (M : mem) (st : ist) (rv : Z) (lf cf : Z -> Z),
    sinv cx st lf cf -> s_regs_leave cx st rv R [] ->
    s_std cx fin M -> st_at (run_segments R_segs rc_inp rc_sp rc_mb) cx st M -> s_lo cx st M -> s_bk cx st M ->
    mem_arr 2 (run_segments R_segs rc_inp rc_sp rc_mb) M (c_p cx + 168) N_LENS lf -> mem_arr 4 (run_segments R_segs rc_inp rc_sp rc_mb) M (c_p cx + 1384) N_CODES cf ->
    mpostL (run_segments R_segs rc_inp rc_sp rc_mb) M0 M (fp_loop cx) ->
    realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) L_LEAVE (zupd R []) M MD) T.
(* [comment removed for export] *)
Definition KLEAVE_LD : Prop :=
  forall (R : tree Z) (M : mem) (st : ist) (lf cf : Z -> Z),
    sinv cx st lf cf -> s_regs_leave_ld cx st R [] ->
    s_std cx fin M -> st_at (run_segments R_segs rc_inp rc_sp rc_mb) cx st M -> s_ret cx st M -> s_lo cx st M -> s_bk cx st M ->
    mem_arr 2 (run_segments R_segs rc_inp rc_sp rc_mb) M (c_p cx + 168) N_LENS lf -> mem_arr 4 (run_segments R_segs rc_inp rc_sp rc_mb) M (c_p cx + 1384) N_CODES cf ->
    mpostL (run_segments R_segs rc_inp rc_sp rc_mb) M0 M (fp_loop cx) ->
    realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) L_LEAVE_LD (zupd R []) M MD) T.
(* [comment removed for export] *)
Definition KLEAVE_LD2 : Prop :=
  forall (R : tree Z) (M : mem) (st : ist) (lf cf : Z -> Z),
    sinv cx st lf cf -> s_regs_leave_ld2 cx st R [] ->
    s_std cx fin M -> st_at (run_segments R_segs rc_inp rc_sp rc_mb) cx st M -> s_ret cx st M -> s_lo cx st M -> s_bk cx st M ->
    mem_arr 2 (run_segments R_segs rc_inp rc_sp rc_mb) M (c_p cx + 168) N_LENS lf -> mem_arr 4 (run_segments R_segs rc_inp rc_sp rc_mb) M (c_p cx + 1384) N_CODES cf ->
    mpostL (run_segments R_segs rc_inp rc_sp rc_mb) M0 M (fp_loop cx) ->
    realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) L_LEAVE_LD2 (zupd R []) M MD) T.
(* [comment removed for export] *)
Definition KRET : Prop :=
  forall (R : tree Z) (M : mem) (rc m : Z),
    rc mod two64 <> 0 -> s_regs_ret cx rc R [] -> s_std cx fin M ->
    mem_u32 (run_segments R_segs rc_inp rc_sp rc_mb) M (c_p cx + 8) m -> reach m ->      (* [comment removed for export] *)
    mpostL (run_segments R_segs rc_inp rc_sp rc_mb) M0 M (fp_loop cx) ->
    realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) L_RET (zupd R []) M MD) T.
End K.

Ltac open_kmem H := let STD := ident:(STD) in let SAT := ident:(SAT) in let SRET := ident:(SRET) in let SLO := ident:(SLO) in let Hlens := ident:(Hlens) in let Hcodes := ident:(Hcodes) in let HP0 := ident:(HP0) in let SBK := ident:(SBK) in (first [ dand H as (STD & SAT & SRET & SLO & Hlens & Hcodes & HP0 & SBK)
        | (* [comment removed for export] *)
          let S := fresh "SBK" in dand H as (STD & SAT & SRET & SLO & Hlens & Hcodes & HP0 & S) ]).

(* [comment removed for export] *)
Ltac sbk_modes := icx_cbn; cbv [HEAD FLAGS TIME OS EXLEN EXTRA NAME COMMENT HCRC DICTID DICT TYPE TYPEDO STORED COPY_ COPY
                                TABLE LENLENS CODELENS LEN_ LEN LENEXT DIST DISTEXT MATCH LIT CHECK LENGTH DONE BAD MEM SYNC];
                  first [ discriminate | lia_std ].
Ltac sbk :=
  first [ assumption
        | match goal with H : s_bk _ _ ?M |- s_bk _ _ ?M =>
            first [ apply (s_bk_same _ _ _ _ H); solve [icx_cbn; first [reflexivity | assumption | lia_std]]
                  | apply (s_bk_other _ _ _ _ H); solve [sbk_modes] ] end
        | eapply s_bk_free;
          [ icx_cbn; cbv [STATE_SIZE];
            first [ assumption | match goal with S : s_std _ _ _ |- _ => exact (proj1 (proj2 (proj2 S))) end ]
          | icx_cbn; lia_std | icx_cbn; cbv [STATE_SIZE]; lia_std | solve [sbk_modes] | solve [sbk_modes] ] ].

(* [comment removed for export] *)
Definition KALL {RCa1 : RunCtx}  (cx : ictx) (fin : Z -> Z) (MD : Model) (T : TSet) (M0 : mem) (B : Z) : Prop :=
  KDISP cx fin MD T M0 B /\ KREDISP cx fin MD T M0 B /\ KREDISP_A1 cx fin MD T M0 B /\
  KBADMSG_A0 cx fin MD T M0 B /\ KBADMSG_A5 cx fin MD T M0 B /\ KBADMSG_A5B cx fin MD T M0 B /\ KBADMSG_A1 cx fin MD T M0 B /\
  KLEAVE cx fin MD T M0 /\ KLEAVE_LD cx fin MD T M0 /\ KLEAVE_LD2 cx fin MD T M0 /\ KRET cx fin MD T M0.
Ltac open_K H := dand H as (KD & KRD & KRD1 & KB0 & KB5 & KB5B & KB1 & KL & KLL & KLL2 & KRT).

Lemma KALL_mono {RCa1 : RunCtx}  : forall cx fin MD T M0 B B', B' <= B -> KALL cx fin MD T M0 B -> KALL cx fin MD T M0 B'.
Proof.
  intros cx fin MD T M0 B B' HB K. open_K K.
  unfold KALL, KDISP, KREDISP, KREDISP_A1, KBADMSG_A0, KBADMSG_A5, KBADMSG_A5B, KBADMSG_A1 in *.
  split_conj; try assumption; intros; first [eapply KD | eapply KRD | eapply KRD1 | eapply KB0 | eapply KB5 | eapply KB5B | eapply KB1];
    try eassumption; lia_std.
Qed.

(* [comment removed for export] *)
Definition arm_stmt {RCa1 : RunCtx}  (L X : Z) : Prop :=
  forall (cx : ictx) (fin : Z -> Z) (MD : Model) (T : TSet) (M0 : mem)
         (Rb : tree Z) (l : list (positive * Z)) (M : mem) (st : ist) (lf cf : Z -> Z),
    ctx_ok ROMHI_T cx -> m_halted MD = None -> (forall i, 0 <= i < c_n cx -> 0 <= fin i < 256) ->
    t_mode st = X -> sinv cx st lf cf ->
    s_regs_arm cx st Rb l -> k_mem cx fin M0 st lf cf M ->
    KALL cx fin MD T M0 (meas cx st) ->
    realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) L (zupd Rb l) M MD) T.

(* [comment removed for export] *)
Definition arm_stmt_ob {RCa1 : RunCtx}  (L X : Z) : Prop :=
  forall (cx : ictx) (fin : Z -> Z) (MD : Model) (T : TSet) (M0 : mem)
         (Rb : tree Z) (l : list (positive * Z)) (M : mem) (st : ist) (lf cf : Z -> Z),
    ctx_ok ROMHI_T cx -> c_ob cx + c_osz cx <= c_u cx - FRA ->
    m_halted MD = None -> (forall i, 0 <= i < c_n cx -> 0 <= fin i < 256) ->
    t_mode st = X -> sinv cx st lf cf ->
    s_regs_arm cx st Rb l -> k_mem cx fin M0 st lf cf M ->
    KALL cx fin MD T M0 (meas cx st) ->
    realizes (run_segments R_segs rc_inp rc_sp rc_mb) (zcfg (run_segments R_segs rc_inp rc_sp rc_mb) L (zupd Rb l) M MD) T.
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition memcpy_spec_t {RCa1 : RunCtx}  : Prop := memcpy_spec_at (run_segments R_segs rc_inp rc_sp rc_mb) A_MEMCPY.
Definition itable_spec_t {RCa1 : RunCtx}  : Prop := itable_spec_at (run_segments R_segs rc_inp rc_sp rc_mb) L_ITABLE FR_IT.
Definition ifast_spec_t {RCa1 : RunCtx}  : Prop := ifast_spec_at (run_segments R_segs rc_inp rc_sp rc_mb) L_IFAST FR_IF.
(* [comment removed for export] *)
Definition adler32_spec_t {RCa1 : RunCtx}  : Prop := adler32_spec_at (run_segments R_segs rc_inp rc_sp rc_mb) A_ADLER32 FR_AD rom_ok.
(* [comment removed for export] *)
Definition adler32_null_spec_t {RCa1 : RunCtx}  : Prop := adler32_nullF_spec_at (run_segments R_segs rc_inp rc_sp rc_mb) A_ADLER32 FR_AD.
