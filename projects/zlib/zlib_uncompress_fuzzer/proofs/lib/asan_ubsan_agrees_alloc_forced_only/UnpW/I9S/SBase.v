(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.IK Require IConj.
Import OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.IK.IConj.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.zspec.zmodel Require Import ZIface InflateState InflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import PropExec CatExec CatSim SeqExec StoreOk ShapeAlg.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.UnpW.I9S Require Export Base.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.IK Require Export ZArr ZArr4 ZRd IDefs IMem ITac ISpecs IGlue.
From OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_SBase () := KReplay.lz_vm "#$4EI99OSSVerify6Proofs4zlibFzlib_uncompress_fuzzer3libSasan_ubsan_agrees_alloc_forced_only2IK5IDefs4ictx00C!t5|4ZMem3memI47Corelib4Init9Datatypes4list00!sF=prod!sF/7Numbers7BinNums1Z!u7~K6ZCallL7m!sJ$LC;!t7x4UnpW3I9S5SBase3FXG7i_frameC56Stdlib6ZArith6BinInt1Z2leK!v3?1!s`<3addC!yp~Defs3c_u!tm@3!sD=8positive02!sKG3!t6@!siH1!yW~!yW%8disj_all!w?~IConj9elim_treeK!t8~Conj5ctree02!t6~!t6/1!#4T~Mem7mem_u64C:!~A~I9S:i9s_code_06R_segs!}B~!}B'K!t2~!t2%kRA!t2~!t2&S0!t2~!t2'1!t2~!t2'2!t2~!t2'3!t2~!t2'4!t2~!t2'5!t2~!t2'6!t2~!t2'7!t2~!t2'8!t2~!t2'9!t2~!t2$4kS10!t3~!t3+!~H~!~H%9JTAB_ADDR!#82~!#82%p!#Cw<sub!tO~!tO'n!t2~!t2$6c_cin!#JJ25Logic3and00K!sA<!#Ci~!#Ci$?!#?#%_!#JJ%K!#La@1I4!wu&9micromega:ZM!s1';!x2%!tw$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#O/<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE!sIF2K!v=A1!sF<6option02!wF<8B!ul&C!yo@CZ!sT$Checker_sound!|E82eq01!x==bool!}#4!sF31I!t$;0!ttA=!tt0C!{G<4fin!#R'}4IMem<!#Nz&_sub!#Z1~Defs3!#X]%5stdpp9bitvector;definitions2bv!w@/!#RT3N02!v1~IMem7st_rest!#X^~!#X^09wb_bounds!#;,;6of_natC!|Q<length!#:D~Defs:STATE_SIZE!#Z[=t!|$9or00!#\S~!#\S1st_holeC8!t@x7CatExec6wbyte!#RF~ZStep3w6!#KV}!#U{,3!#N}~!#@x$t_last!t5~!t5$7t_fla!#W$~!#W$$7t_whave!t6~!t6+nex!vV~!vV%8t_!#3R~!#3R+8t_offse!xx~!xx+extra!t6~!t6%cp_addr!t6~!t6$4t_lc!t3~!t3'd!t3~!t3+lb!u@~!u@+b!yz~!yz'ncode!#6;~!#6;%nlen!uE~!uE+di!#7K~!#7K'shav!#rh<3mul!y7~!y7'nx!t3}4ZMem=!#<K%!#uO$!#SEA2K!#J^?!#SE/2!#OIC5Psatz06!sOK!#O-<3nat!sEC1!u2N1!#UQ?3!#S5E6!sJF5!#RcH5!xp~ZMem5zdisj!t~F3!zI~!zI,64!#|r%!t;}!#Mc%rm_a!#3O~!}z$3c_q!t2~!t2$5t_ci!#6y~!#4<$c_ob!#9=~!#9=%cou!w\~!w\%5c_osz!uC~!uC'hold!t5~!t5'bits!#4b?1".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition ROMHI_S : Z := 135168.     (* [comment removed for export] *)
Definition FR_INF : Z := 240.         (* [comment removed for export] *)
Definition FR_UW : Z := 48.           (* [comment removed for export] *)
Definition FR_IT : Z := 192.          (* [comment removed for export] *)
Definition FR_IF : Z := 112.          (* [comment removed for export] *)
Definition FR_AD : Z := 32.           (* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition L_INFLATE : Z := 86600.   (* [comment removed for export] *)
Definition L_DISP    : Z := 86968.   (* [comment removed for export] *)
Definition L_DISP10  : Z := 86964.   (* [comment removed for export] *)
Definition L_SETMODE : Z := 86960.   (* [comment removed for export] *)
Definition L_DISP0   : Z := 86976.   (* [comment removed for export] *)
Definition L_LEAVE   : Z := 93664.   (* [comment removed for export] *)
Definition L_LEAVE_LD : Z := 93660.  (* [comment removed for export] *)
Definition L_RET     : Z := 94056.   (* [comment removed for export] *)
Definition L_NEED_DICT : Z := 94220. (* [comment removed for export] *)
Definition L_MEM     : Z := 93720.   (* [comment removed for export] *)
Definition L_RELOAD_A1 : Z := 91788. (* [comment removed for export] *)
Definition L_RELOAD_RA : Z := 91792. (* [comment removed for export] *)
Definition L_RELOAD  : Z := 91796.   (* [comment removed for export] *)
Definition L_BADMSG_S11 : Z := 91820. (* [comment removed for export] *)
Definition L_BADMSG_S10 : Z := 93088. (* [comment removed for export] *)
Definition L_BADMSG_A3 : Z := 92940.  (* [comment removed for export] *)
(* [comment removed for export] *)  (* [comment removed for export] *)
Definition L_LEAVE_A4 : Z := 93528.  (* [comment removed for export] *)
(* [comment removed for export] *) (* [comment removed for export] *)
(* [comment removed for export] *) (* [comment removed for export] *)
(* [comment removed for export] *) (* [comment removed for export] *)
(* [comment removed for export] *) (* [comment removed for export] *)
(* [comment removed for export] *)  (* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition L_HEAD : Z := 87012.      (* [comment removed for export] *)
Definition L_DICTID : Z := 87204.    (* [comment removed for export] *)
Definition L_DICT : Z := 87764.      (* [comment removed for export] *)
Definition L_TYPE : Z := 87836.      (* [comment removed for export] *)
Definition L_TYPEDO : Z := 87852.    (* [comment removed for export] *)
Definition L_STORED : Z := 87284.    (* [comment removed for export] *)
Definition L_COPY_ : Z := 88032.     (* [comment removed for export] *)
Definition L_COPY : Z := 88040.      (* [comment removed for export] *)
Definition L_TABLE : Z := 87368.     (* [comment removed for export] *)
Definition L_LENLENS : Z := 87656.   (* [comment removed for export] *)
Definition L_CODELENS : Z := 87188.  (* [comment removed for export] *)
Definition L_LEN_ : Z := 91872.      (* [comment removed for export] *)
Definition L_LEN : Z := 91880.       (* [comment removed for export] *)
Definition L_LENEXT : Z := 87116.    (* [comment removed for export] *)
Definition L_DIST : Z := 92460.      (* [comment removed for export] *)
Definition L_DISTEXT : Z := 87196.   (* [comment removed for export] *)
Definition L_MATCH : Z := 93036.     (* [comment removed for export] *)
Definition L_LIT : Z := 87088.       (* [comment removed for export] *)
Definition L_CHECK : Z := 87580.     (* [comment removed for export] *)
Definition L_LENGTH : Z := 87672.    (* [comment removed for export] *)
Definition L_DONE : Z := 94244.      (* [comment removed for export] *)
(* [comment removed for export] *)
Definition L_UW : Z := 94284.        (* [comment removed for export] *)
Definition L_UW_CALL : Z := 93704.   (* [comment removed for export] *)
Definition L_UW_RET : Z := 93708.    (* [comment removed for export] *)
Definition T_ZW : Z := 94360.        (* [comment removed for export] *)
Definition L_ZB : Z := 94364.        (* [comment removed for export] *)
Definition L_ITABLE : Z := 95788.    (* [comment removed for export] *)
Definition L_IFAST : Z := 99284.     (* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition s_fix (cx : ictx) (Rb : tree Z) (l : list (positive * Z)) : Prop :=
  zget_l Rb l kSP = c_u cx + -240 /\ zget_l Rb l kGP = c_K cx kGP /\ zget_l Rb l kTP = c_K cx kTP /\
  zget_l Rb l kS0 = c_p cx /\ zget_l Rb l kA0 = c_u cx /\ zget_l Rb l kA1 = 0 /\
  zget_l Rb l kRA = c_p cx + 168 /\ zget_l Rb l kT6 = -16180 /\ zget_l Rb l kT4 = 30 /\ zget_l Rb l kT5 = JTAB_ADDR /\
  zget_l Rb l kS6 = 16209.

(* [comment removed for export] *)
Definition s_vars (cx : ictx) (st : ist) (Rb : tree Z) (l : list (positive * Z)) : Prop :=
  zget_l Rb l kS9 = c_n cx - t_cin st /\
  zget_l Rb l kS4 = c_ob cx + t_cout st /\ zget_l Rb l kS3 = c_osz cx - t_cout st /\
  zget_l Rb l kS8 = t_hold st /\ zget_l Rb l kS1 = t_bits st /\ zget_l Rb l kS7 = t_out st.

(* [comment removed for export] *)
Definition s_regs_disp (cx : ictx) (st : ist) (Rb : tree Z) (l : list (positive * Z)) : Prop :=
  s_fix cx Rb l /\ s_vars cx st Rb l /\ zget_l Rb l kS10 = c_q cx + t_cin st.
(* [comment removed for export] *)
Definition s_regs_d10 (cx : ictx) (st : ist) (Rb : tree Z) (l : list (positive * Z)) : Prop :=
  s_fix cx Rb l /\ s_vars cx st Rb l /\ zget_l Rb l kS11 = c_q cx + t_cin st.
(* [comment removed for export] *)
Definition s_regs_d0 (cx : ictx) (st : ist) (Rb : tree Z) (l : list (positive * Z)) : Prop :=
  s_fix cx Rb l /\ s_vars cx st Rb l /\ zget_l Rb l kS11 = c_q cx + t_cin st /\ zget_l Rb l kA2 = t_mode st.
(* [comment removed for export] *)
Definition s_regs_arm (cx : ictx) (st : ist) (Rb : tree Z) (l : list (positive * Z)) : Prop :=
  s_fix cx Rb l /\ s_vars cx st Rb l /\ zget_l Rb l kS11 = c_q cx + t_cin st.
(* [comment removed for export] *)
Definition s_regs_leave (cx : ictx) (st : ist) (rv : Z) (Rb : tree Z) (l : list (positive * Z)) : Prop :=
  zget_l Rb l kSP = c_u cx + -240 /\ zget_l Rb l kGP = c_K cx kGP /\ zget_l Rb l kTP = c_K cx kTP /\
  zget_l Rb l kS0 = c_p cx /\ zget_l Rb l kA0 = c_u cx /\ zget_l Rb l kA1 = 0 /\
  zget_l Rb l kS11 = c_q cx + t_cin st /\ zget_l Rb l kS9 = c_n cx - t_cin st /\
  zget_l Rb l kS4 = c_ob cx + t_cout st /\ zget_l Rb l kS3 = c_osz cx - t_cout st /\
  zget_l Rb l kS8 = t_hold st /\ zget_l Rb l kS1 = t_bits st /\
  zget_l Rb l kS2 = rv /\ zget_l Rb l kS7 = t_out st /\ zget_l Rb l kS6 = 16209.
(* [comment removed for export] *)
Definition s_regs_leave_ld (cx : ictx) (st : ist) (Rb : tree Z) (l : list (positive * Z)) : Prop :=
  zget_l Rb l kSP = c_u cx + -240 /\ zget_l Rb l kGP = c_K cx kGP /\ zget_l Rb l kTP = c_K cx kTP /\
  zget_l Rb l kS0 = c_p cx /\ zget_l Rb l kA0 = c_u cx /\ zget_l Rb l kA1 = 0 /\
  zget_l Rb l kS11 = c_q cx + t_cin st /\ zget_l Rb l kS9 = c_n cx - t_cin st /\
  zget_l Rb l kS4 = c_ob cx + t_cout st /\ zget_l Rb l kS3 = c_osz cx - t_cout st /\
  zget_l Rb l kS8 = t_hold st /\ zget_l Rb l kS1 = t_bits st /\ zget_l Rb l kS7 = t_out st /\ zget_l Rb l kS6 = 16209.
(* [comment removed for export] *)
Definition s_regs_ret (cx : ictx) (rc : Z) (Rb : tree Z) (l : list (positive * Z)) : Prop :=
  zget_l Rb l kSP = c_u cx + -240 /\ zget_l Rb l kGP = c_K cx kGP /\ zget_l Rb l kTP = c_K cx kTP /\
  zget_l Rb l kS5 = rc.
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
Definition i_frame (cx : ictx) (M : mem) : Prop :=
  let u := c_u cx in let p := c_p cx in let K := c_K cx in
  mem_u64 R_segs M (u + -8) (K kRA) /\ mem_u64 R_segs M (u + -16) (K kS0) /\ mem_u64 R_segs M (u + -24) (K kS1) /\
  mem_u64 R_segs M (u + -32) (K kS2) /\ mem_u64 R_segs M (u + -40) (K kS3) /\ mem_u64 R_segs M (u + -48) (K kS4) /\
  mem_u64 R_segs M (u + -56) (K kS5) /\ mem_u64 R_segs M (u + -64) (K kS6) /\ mem_u64 R_segs M (u + -72) (K kS7) /\
  mem_u64 R_segs M (u + -80) (K kS8) /\ mem_u64 R_segs M (u + -88) (K kS9) /\ mem_u64 R_segs M (u + -96) (K kS10) /\
  mem_u64 R_segs M (u + -104) (K kS11) /\
  mem_u64 R_segs M (u + -120) (u) /\
  mem_u64 R_segs M (u + -128) 0 /\
  mem_u64 R_segs M (u + -136) JTAB_ADDR /\
  mem_u64 R_segs M (u + -144) (-16180) /\
  mem_u64 R_segs M (u + -152) (p + 168) /\
  mem_u64 R_segs M (u + -168) (p + 7160) /\
  mem_u64 R_segs M (u + -184) (c_n cx - c_cin0 cx) /\
  mem_u64 R_segs M (u + -192) (-5) /\
  mem_u64 R_segs M (u + -200) (p + 160) /\
  mem_u64 R_segs M (u + -208) (p + 808) /\
  mem_u64 R_segs M (u + -216) (p + 1384) /\
  mem_u64 R_segs M (u + -224) (p + 136) /\
  mem_u64 R_segs M (u + -232) (p + 140).
(* [comment removed for export] *)
Definition s_ret (cx : ictx) (st : ist) (M : mem) : Prop := mem_u64 R_segs M (c_u cx + -160) (t_ret st).
(* [comment removed for export] *)
Definition s_out (cx : ictx) (st : ist) (M : mem) : Prop := True.

(* [comment removed for export] *)
Definition i_frame_ok (cx : ictx) (a k : Z) : Prop :=
  a + k <= c_u cx + -240 \/ c_u cx <= a \/
  (c_u cx + -160 <= a /\ a + k <= c_u cx + -152) \/ (c_u cx + -176 <= a /\ a + k <= c_u cx + -168) \/
  (c_u cx + -112 <= a /\ a + k <= c_u cx + -104).

Lemma i_frame_frame : forall cx M a bs,
  i_frame cx M -> 0 <= c_u cx + -1024 -> c_u cx + 208 <= two64 -> 0 <= a -> 0 < Z.of_nat (length bs) -> a + Z.of_nat (length bs) <= two64 ->
  i_frame_ok cx a (Z.of_nat (length bs)) ->
  i_frame cx (wbytes M (w64 a) bs).
Proof.
  intros cx M a bs H Hu1 Hu2 Ha Hl Ha2 D. unfold i_frame, i_frame_ok in *.
  dand H as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17 & A18 & A19 & A20 & A21 & A22 & A23 & A24 & A25 & A26).
  repeat split; (apply mem_u64_frame; [assumption | unfold zdisj; lia_std]).
Qed.

Lemma i_frame_magreeL : forall cx M0 M rs,
  magreeL M0 M rs -> i_frame cx M0 -> 0 <= c_u cx + -1024 -> c_u cx + 208 <= two64 ->
  disj_all (c_u cx + -240) 64 rs -> disj_all (c_u cx + -168) 8 rs -> disj_all (c_u cx + -152) 40 rs -> disj_all (c_u cx + -104) 104 rs ->
  i_frame cx M.
Proof.
  ltac2:(KReplay.run1z (kr_t_SBase ()) [] "#&Kqp%1p%2p%3p%4p%5p%6p'2g0000g001WS10Q10g003:S11g003Zg004:S12Q12O2O1g004Xf2f1f0O3g006AS13f4f3O2g0083S14g008OS15g008mS16g009JS17f5!se$:nS18g00;LS19Q!s%=g00<1S1:O1O1S1;O1S1<O1S1=O1S1>O1S1?O1S1@O1!sH%AO1S1BO2O2Q14Q16Q17f6!t@$<VS1C!t%2=4S1D!s4$DQ!t2'EO1S1F!sv'GO1S1HO1S1IO2Q!sg1!s%~!s%`A!u3%!s$~!s$0S1J!xe$=YS1K!w9&7O1Q18!te1D!s%'!w/&LO1S1M!sj'N!s,%O!w+&!xD$Pf4O3Q!s{+8!s{3D!s+-!s{&QO1S1RO1S1S!t$'TO1S1U!s~&!yS$Vf5!s~/9!s~6DQ!z'%W!u^/X!xq0R!s;%YO1S1Zf6!sx/:!sx&!yT$[!s\&!s3$\f7!|@$?Cg00@mS1]g00BUS1^g00D=S1_g00EdS1`f:!ss&;!ss&!u1$aO2S1bg00GVS1cf;g00I:S1dO2S1eO4S1fO1Q1]Q1^Q1_Q!sl6!|G$gO2S1hQ!sg&J^S1iO2S1jO4!sdB!up%!|1$kO1S1lO1S1mO2S1n!st'LBS1oO2S1p!stD!}v$qO2S1r!sd'MfS1sO2S1t!sdD!w?$uO2S1v!sd'OJS1wO2S1x!u@G!u3$yO1S1zO2S1{!sl'PnS1|O2S1}!v-J9Q!{3%~!y$$20O1S21O2S22!sy'RRS23O2S24!syD?O1S25O2S26!sd'T6S27O2S28!t_M!zw&S29O1S2:O2S2;!sv'UZS2<O2S2=!svGYO1S2>O1S2?O2S2@!sl'W>S2AO2S2B!tdMDQ!}X$2C!|c+2DO2S2E!s{'XbS2FO2S2G!s{GyO1S2HO1S2IO2S2J!sl'ZFS2KO2S2L!slA[O2S2M!s\'[kS2NO2S2O!tJDNO1S2PO2S2Q!s=&!sYD@O1S2RO2S2SQ15!vQP<O1S2T!vO'UO1S2VO2S2Wg00]PS2X!stF29!sd%YO2S2Z!t1-!#6C'D!s8-DQ!#7@&!s$3S2[!t<AXO2S2\Q16g00_:S2]!s=%CQ1TO1S2^O2S2_!siAUO2S2`Q16Q!sd-!#7D1!s%/FO1S2a!tz7bO2S2c!w3O!zY,O1S2dO2S2eg00`^S2fg00a;S2gf;O1g00b_S2h!xj$2S2i!wJGH!s|%jO2S2k!s;$!{t$l!x|Pk!sk%m!tr'nO2S2o!vL42>!sE%pO2S2q!t0D!|T$rO2S2s!w?=!tC'!t$%tO2S2u!u2L!wh,S2vO2S2w!xP>!s+%SO!x>2xO2S2y!tAI20!s\'zO2S2{!t<1!|U%|O2S2!#85%!wBG~!t[/~O2S30!u;8DQ!}f'O1S31O2S32O4O1O2!s$Sg00dFS33!tk&9Q1bQ1eO4Q!s9/hQ1j!s92nQ1p!s92rQ1t!s92vQ1x!s92{Q1}!s9122Q24!s926Q28!s92;Q2=!s92@Q2B!s92EQ2G!s92JQ2L!s92MQ2O!s92!#6g+!s=0!#6K$!s90WQ2X!s92ZQ2[!s92\Q2_!s92`Q2c!s92eQ2i!s92kQ2l!s92oQ2q!s92sQ2u!s92wQ2y!s92{Q2}O4!s6+30Q!y>$2!s$Sf6Q1f!sm&;!z~&<O1Q1gO2Q1cf<Q1iO2!t8+<!sI&=O1Q1m!sI%=Q1o!sI-=!sI&>O1Q1q!sI%>Q1s!sI->!sI&?O1Q1u!sI%?Q1w!sI-?!sI&@O1Q1z!sI%@Q1|!sI-@!sI&AO1Q21!sI%AQ23!sI-A!sI&BO1Q25!sI%BQ27!sI-B!sI&CO1Q2:!sI%CQ2<!sI-C!sI&DO1Q2?!sI%DQ2A!sI-D!sI&EO1Q2D!sI%EQ2F!sI-E!sI&FO1Q2I!sI%FQ2K!sI-F!sI&GO!#?I$Q1cfGQ2N!sI-G!sI&HO1Q2PO2!s2&!sF+H!sF&IO1Q2RO2!{K%!sB%I!sB&JO1Q2VO2!{T%!sB%J!sB&KO1Q2YO2!{]%!sB%!#Kc&LO!#=<$Q!#4g$LO1Q2^!tj-L!sN&MO!#<y$!sN&MO1Q2b!sN-M!sN&NO1Q2dO2Q2fQ2g!s5%hfNO1!sR-N!sR&OO1Q2jO2!|Q%!sB%O!sB&PO1Q2n!t>+!s5$p!sj-P!sN&QO1Q2r!sN+!s5$t!sN-Q!sN&RO1Q2v!sN+!s5$x!sN-R!sN&SO1Q2z!sN+!s5$!z_/S!sN&TO1Q2~!sN+TO1Q3!uZ$g00daS3!sV3UO1Q1aO2S35Q1cfUQ1dO2S36!~a/!sR0gO2S37!sR&iO2S38O4S39!sU:mO2S3:!sU&oO2S3;O4S3<!sU:qO2S3=!sU&sO2S3>O4S3?!sU:uO2S3@!sU&wO2S3AO4S3B!sU:zO2S3C!sU&|O2S3DO4S3E!sU921O2S3F!sU%23O2S3GO4S3H!sU:5O2S3I!sU&7O2S3JO4S3K!sU::O2S3L!sU&<O2S3MO4S3N!sU:?O2S3O!sU&AO2S3PO4S3Q!sU:DO2S3R!sU&FO2S3SO4S3T!sU:IO2S3U!sU&KO2S3VO4S3W!vg:[O2S3X!sU&NO2S3YO4S3Z!t+:PO2S3[!s5&O4S3\!sO:RO2S3]Q15O4S3^!sK:VO2S3_Q2XO4S3`!sK:YO2S3aQ2[O4S3b!u=:XO2S3cQ!|9%!s]$^O2S3dO4S3e!sZ:UO2S3f!sZ/bO2S3gO4S3h!t[:!|a$i!#4%%!s8$h!v$$2S3jO4S3k!s^:jO2S3lQ2lO4S3m!sK:nO2S3n!t_/pO2S3oO4S3p!sZ:rO2S3q!sZ/tO2S3rO4S3s!sZ:vO2S3t!sZ/xO2S3uO4S3v!sZ:!}#$w!sZ/!}+$xO4S3y!sW7~O2S3z!sW-!#Em${O4S3!sa$}O2S3~O2S40O2S41O2S42O2S43O2S44O2S45O2S46O2S47O2S48O2S49O2S4:O2S4;O2S4<O2S4=O2S4>O2S4?O2S4@O2S4AO2S4BO2S4CO2S4DO2g00e<S4EQ1`fTfSfRQ35Q36fQfIQ12g00fmS4Fg00gMS4GO1Q11Q4GO1g00h9Q12f!tq$Hg00hWS4IQ1!#hh$i5S4Jg00iYS4K!s;'jDS4Lg00jcS4MQ4Mg00kCS4Ng00kcS4OQ!sQ&Q4LQ!sG$Q!sB$lGS4P!t[%m2S4QQ12Q1!u|$Rg00mUS4Sg00n<S4T!sL%n_!sI$!v-$UQ!sW&BO2O3O4g00oBS4VO7S4Wg00obS4XQ4MO1Q!tO9Q!tJ$Q4RQ4SQ!t0$Q!s{,aO2O3S4YO4Q4VO7O8g010D!sm,NO2S4Zg010ff0f2g011Xg0122S4[g012RS4\O2g0132Q!s8$3Lf0f2O2Q4\O3dg0148!ue%f1O3O4S4]i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123!sr$4Q15Q16f0!v3%2S4^!s;,!#;u%4_O2pB1000pB1123f0Q17fVO1fPO2S4`i247__arith!t6$4!v6$FQ!y9/Q4HQ!y$&Q4J!vz9!w9@!w32IO2O3!wL$!s6%JO2S4a!wA&S4bQ!x7I!s|%Y!sl'VO2S4cO3S4d!t&$!sw'O8Q4ZQ4]!w-%!vz%!vq%!vi1!vf$IO!t^'e!#oY%4_!t%$!s<$!vg9OO2S4!x5%4g014WS4gfRQ3XQ1\Q35Q1VfJ!vtC!v]O[!zj%h!u\$!zp'!uZN[O2S4i!s3&!y:$j!uQ$!uK/O1S4k!y#I!u1@d!|{-h!u7'\!u7%l!u1QQ4j!wP&6Q4i!sl$S4m!u0'Q!t}'O8O;Q34Q39Q4DQ!#5f/7Q38fQfHQ!{IYWQ!#3g]g!uj%n!zSN!~+2gO2S4o!zC1Q4`!}l`!|yQnQ!|n%p!|nT!|\,o!|\9Q!|O'Q!|J/7!|Je!|4%n!z%O!|&+!w8$q!yx4!t^`!vZ%!{aTq!vU%!{V?<Q4C!{V1:Q3;fQfG!{V~!{V<m!{V%r!{V]mO2S4s!{V~!{VDr!{V&t!{V^s!{VO:!{Vkr!{VX!w8$u!{Vqt!{VYu!{VE?Q4B!{V1=Q3>fQfF!{V~!{V<q!{V%v!{V]qO2S4w!{V~!{VDv!{V&x!{V^w!{VO=!{Vkv!{VX!w8$y!{Vqx!{VYy!{VEBQ4A!{V1@Q3AfQfE!{V~!{V<u!{V%z!{V]uO2S4{!{V~!{VDz!{V&|!{V^{!{VO@!{Vkz!{VX!w8$}!{Vq|!{VY}!{VEEQ4@!{V1CQ3DfQfD!{V~!{V<z!{V%~!{V]zO2S50!{V~!{VD~!{V%51!{V]50!{VOC!{Vk~!{VX!w8$2!{Vp!vZ&!{VS52!{VEHQ4?!{V1FQ3GfQfC!{V~!{V;21!{V$53!{V\21O2S54!{V~!{VC53!{V&5!{V^4!{VOF!{Vj!w=+!{VP!w8%6!{Vq5!{VY6!{VEKQ4>!{V1IQ3JfQfB!{V~!{V<5!{V%7!{V]5O2S58!{V~!{VD7!{V&9!{V^8!{VOI!{Vk7!{VX!w8$:!{Vq9!{VY:!{VENQ4=!{V1LQ3MfQfA!{V~!{V<:!{V%;!{V]:O2S5<!{V~!{VD;!{V&=!{V^<!{VOL!{Vk;!{VX!w8$>!{Vq=!{VY>!{VEQQ4<!{V1OQ3PfQf@!{V~!{V<?!{V%?!{V]?O2S5@!{V~!{VD?!{V&A!{V^@!{VOO!{Vk?!{VX!w8$B!{VqA!{VYB!{VETQ4;!{V1RQ3SfQf?!{V~!{V<D!{V%C!{V]DO2S5D!{V~!{VDC!{V&E!{V^D!{VOR!{VkC!{VX!w8$F!{VqE!{VYF!{VEWQ4:!{V1UQ3VfQf>!{V~!{V<I!{V%G!{V]IO2S5H!{V~!{VDG!{V&I!{V^H!{VOU!{VkG!{VX!w8$J!{VqI!{VYJ!{VEZQ49!{V1XQ3YfQf=!{V~!{V,h!{@\1[O2S5K!{@~!{@C4h!{@&L!{@^K!{@OX!#bXjh!{@R4i!{6qL!{6X4i!{6E\Q48!{61!$L$&fQf<!{:~!{:,!#7j1P!#7j$M!#7j\PO2S5N!#7j~!#7jBM!{P&O!{P^N!{PIcQ1Z!w{$VfK!{P`!wM11X!wM%PQ4SQ!wS+!z8Jf0!$P|$5Q!#82%!wX$R!{zqO!yS,5P!u+'Z!u+%S!#8HRR!w3&6Q5Q!sl$S5T!|C=^Q47!|C1]Q15fQf;Q!|?~!|?;R!uj%U!|?]RO2S5V!|?~!|?DU!|?&W!|?^V!|?O]!|?d!|%&U!z%O!{w+!w8$X!{wq!vZ$!{aUX!vU%!{V?`Q46!{V1_Q2XfQf:!{V~!{V<V!{V%Y!{V]VO2S5Z!{V~!{VDY!{V&[!{V^Z!{VO_!{VkY!{VX!w8$\!{Vq[!{VY\!{VEbQ45!{V1aQ2[fQf9!{V~!{V<Y!{V%]!{V]YO2S5^!{V~!{VD]!{V&_!{V^^!{VOa!{Vk]!{VX!w8$`!{Vq_!{VY`!{VEeQ44!{V1cQ3dfQf8!{V~!{V+5P!{@\!#E<$a!{@~!{@DP!{@&b!{@^a!{@Oc!{@kP!{@R5Q!{6qb!{6YQ!{6EhQ43!{61fQ3gfQf7!{6~!{6+!#M`2U!#7f$c!{L]UO2S5d!{L~!{LDc!{L&e!{L^d!{LIfQ1V!s+%fL!yv`c!yv$c!yvQf0!w5&fQ5f!{Vq!vZ$5e!{VSf!vU$S5gQ5g!{Y=kQ42!{Y1iQ3jfQf6!{Y~!{Y;2d!{Y%!#c4\2dO2S5i!{Y~!{YD!#c4&j!{Y^i!{YH!%&N,OO2S5kQ1PQ3iQ1VfM!z0_!#472O!w\%l!zF$h!{~U!tk$m!#@p%!wg$n!|0qj!yb,5l!u+'!#aF%o!|FSn!#Zq+m!sl$S5p!|N=mQ41!|N1lQ2lfQf5Q!|N~!|N;j!uj%q!|N]jO2S5r!|N~!|NDq!|N&s!|N^r!|NH!|?&l!|?d!|%&q!#AOO!{w'!w8$t!{wq!vZ$!{aUt!#AY%!{V>pQ40!{V1nQ3ofQf4!{V~!{V<n!{V%u!{V]nO2S5v!{V~!{VDu!{V&w!{V^v!{VOn!{Vku!{VX!w8$x!{Vqw!{VYx!{VEsQ3~!{V1qQ3rfQf3!{V~!{V<r!{V%y!{V]rO2S5z!{V~!{VDy!{V&{!{V^z!{VOq!{Vky!{VX!w8$|!{Vq{!{VY|!{VEvQ3}!{V1tQ3ufQf2!{V~!{V<v!{V%}!{V]vO2S5~!{V~!{VD}!{V%60!{V^~!{VOt!{Vk}!{VXvO2S61!{Vp!vZ%!{VT61!{VEyQ3|!{V1wQ3xfQf1!{V~!{V<!$rF$62!{V]zO2S63!{V~!{VC62!{V&4!{V]63!{VOw!{Vj!w=+!{VQ!w8$5!{Vq4!{VY5!{VA!{M0zQ3{fQf0!{M~!{M<~!{M%6!{M]~O2S67!{M~!{MD6!{M&8!{M^7!{MOz!{Mk6!{MX!w8$9!{Mq8!{MY9!{M@O4!s$Si253A26!t6$5i263A25!s3$6i273A24!s3$7i283A23!s3$8i293A!tj&9i2:3A2!%X'$:i2;3A20!s3$;i2<3A19!s3$<i2=3A18!s3$=i2>3A17!s3$>i2?3A1!tP%?i2@3A1!tP%@i2A3A1!tP%Ai2B3A1!tP%Bi2C3A1!tP%Ci2D3A1!tP%Di2E3A1!tP%Ei2F2A!tO%Fi2G2A!tN%Gi2H2A!tM%Hi2I2A!tL%Ii2J2A!tK%Ji2K2A!tJ%Ki2L2A!tI%Li2M2A!tH%Mi2N2A!tG%NO4Q13f;f9O2ei2O2D!sb%Oi2P2D!sb%Pi2Q2D!sb%Qi2R2D!sb%Ri2S3Hu!s?%Si2T3Hu!s@%Ti2U1H!s1$Ui2V2HA!s2$Vi2W2rs!s2$Wi2X1M!s1$Xi2Y2M!ur%Yi2Z2cx!s2$Zo").
Qed.

(* [comment removed for export] *)
Definition i_hooks (cx : ictx) (M : mem) : Prop :=
  mem_u64 R_segs M (c_u cx + 64) A_ZCALLOC /\ mem_u64 R_segs M (c_u cx + 72) A_ZCFREE.
Lemma i_hooks_frame : forall cx M a bs,
  i_hooks cx M -> 0 <= c_u cx -> c_u cx + 208 <= two64 -> 0 <= a -> 0 < Z.of_nat (length bs) -> a + Z.of_nat (length bs) <= two64 ->
  (a + Z.of_nat (length bs) <= c_u cx + 56 \/ c_u cx + 88 <= a) ->
  i_hooks cx (wbytes M (w64 a) bs).
Proof.
  intros cx M a bs [A B] Hu1 Hu2 Ha Hl Ha2 D. split; (apply mem_u64_frame; [assumption | unfold zdisj; lia_std]).
Qed.
Lemma i_hooks_magreeL : forall cx M0 M rs,
  magreeL M0 M rs -> i_hooks cx M0 -> 0 <= c_u cx -> c_u cx + 208 <= two64 -> disj_all (c_u cx + 56) 32 rs -> i_hooks cx M.
Proof.
  intros cx M0 M rs HA [A B] Hu1 Hu2 D.
  split; (eapply mem_u64_magreeL; [exact HA | eassumption | lia_std | lia_std | eapply (disj_all_sub rs); [exact D | lia_std | lia_std]]).
Qed.

(* [comment removed for export] *)
Definition wb_bounds (u p a len : Z) : Prop :=
  0 <= u + -1024 /\ u + 208 <= two64 /\ 0 <= p /\ p + STATE_SIZE <= two64 /\ 0 <= a /\ 0 < len /\ a + len <= two64.
Lemma i_frame_frame1 : forall cx M a bs,
  i_frame cx M -> wb_bounds (c_u cx) (c_p cx) a (Z.of_nat (length bs)) -> i_frame_ok cx a (Z.of_nat (length bs)) ->
  i_frame cx (wbytes M (w64 a) bs).
Proof. intros cx M a bs H (B1 & B2 & B3 & B4 & B5 & B6 & B7) D. apply i_frame_frame; assumption. Qed.
Lemma i_hooks_frame1 : forall cx M a bs,
  i_hooks cx M -> wb_bounds (c_u cx) (c_p cx) a (Z.of_nat (length bs)) ->
  (a + Z.of_nat (length bs) <= c_u cx + 56 \/ c_u cx + 88 <= a) -> i_hooks cx (wbytes M (w64 a) bs).
Proof. intros cx M a bs H (B1 & B2 & B3 & B4 & B5 & B6 & B7) D. apply i_hooks_frame; try assumption. lia_std. Qed.
Lemma i_cst_frame1 : forall cx M a bs,
  i_cst R_segs cx M -> wb_bounds (c_u cx) (c_p cx) a (Z.of_nat (length bs)) ->
  (a + Z.of_nat (length bs) <= c_u cx + 56 \/ c_u cx + 88 <= a) ->
  (a + Z.of_nat (length bs) <= c_p cx \/ (c_p cx + 8 <= a /\ a + Z.of_nat (length bs) <= c_p cx + 16) \/
   (c_p cx + 24 <= a /\ a + Z.of_nat (length bs) <= c_p cx + 56) \/ (c_p cx + 76 <= a /\ a + Z.of_nat (length bs) <= c_p cx + 88) \/
   (c_p cx + 96 <= a /\ a + Z.of_nat (length bs) <= c_p cx + 7160) \/ c_p cx + 7164 <= a) ->
  i_cst R_segs cx (wbytes M (w64 a) bs).
Proof. intros cx M a bs H (B1 & B2 & B3 & B4 & B5 & B6 & B7) D1 D2. apply i_cst_frame; try assumption; [lia_std | split; assumption]. Qed.
(* [comment removed for export] *)
Definition st_hole (p a k : Z) : Prop :=
  (p + 16 <= a /\ a + k <= p + 28) \/ (p + 32 <= a /\ a + k <= p + 76) \/ (p + 88 <= a /\ a + k <= p + 108) \/ p + 168 <= a.
Lemma st_rest_frameH : forall cx st M a bs,
  st_rest R_segs cx st M -> wb_bounds (c_u cx) (c_p cx) a (Z.of_nat (length bs)) ->
  (a + Z.of_nat (length bs) <= c_p cx + 12 \/ st_hole (c_p cx) a (Z.of_nat (length bs))) ->
  st_rest R_segs cx st (wbytes M (w64 a) bs).
Proof.
  ltac2:(KReplay.run1z (kr_t_SBase ()) [] "#&9pp%1p%2p%3p%4p%5p'2g0000g016Cg001Wg004:S10g003:S11g017ig018Lg00;LS12Q!s%$g00<1S13O1O1S14O1S15!s2%6O1g018jS17g00EdS18f4f3f2O4g01:Qg009JS19f5O1g00_:S1:f5O1f2g01<ES1;g01<eS1<Q16f1O2O1O4g00dFS1=g0083S1>g008OS1?g008mS1@Q19f!tG$0:nQ!tr'!s%15O1S1AO1S1B!tw%CO1!s/%DO1S1EO2O2Q1=Q1>Q!sv/<VS1F!sp/g00=4S1G!s4$GQ!uy'HO1S1I!sy%!s8%JO2Q!sa1!s%~!s%`D!u,,!s$~!s$+S1K!w1,?Q1:f6O1!wC0!s8$g01=ES1LO2Q!sW0f3O2S1MQ1=g01?0S1N!sl$;Q!yH%2O2O1S1OO2!st%f3Q!s3%KO2!s$,g01?LS1P!sJ&4!sf,3!sf%QO2!tY&7O1!x6'H!u5%R!sh'fS1S!sI&f4Q1QO3O2Q17Q18f8f7g01AXS1Tf6g01C>S1U!{N$4O3O4pB1000f0!uz'!z0$8O1Q!zG69O1Q!yd%!vV39!vV4!sR$!vQ56O2S1V!s6$!vL15!ud%W!vL+6Q!s3%!vL0!t]0:!t]<:!t]4:!t]97O2S1X!t]66!t]%Y!t]+7Q!s3%!t]-Q!w|+8!s_,7!s_%ZO!w|';O1Q!wo%Q!wj%;O1f8Q1Z!wj-<f;Q1Tf:Q1Uf9O1f8!w`4!ug$<!ug<=!ug4=!ug9:!s3&!ud19!u'%[!ud+:Q!s3%K!wA5!t>$>!t>4>!t>9;!t>8:!t>%\!t>+;Q!s3%K!vz5<!s],;!s]%]O!vz'?!vz3?O1f<Q1]!vz-@f?Q1Tf>Q1Uf=O1f<!{\7:f@!uH4A!uH9>!uH8=!ti%^!uH+>Q!s3%K!zy6:fB!t&9?!t&8>!t&%_!t&+?Q!s3%K!vJ3@!s[,?!s[%`!vJ+C!vJ3CO1f@Q1`!vJ-DfCQ1TfBQ1UfAO1f@!zF7:fD!u49B!u48A!tW%a!u4+BQ!s3%K!yn2fC!sf8B!sf%b!sf+CQ!s3%K!ur1D!sY,C!sY%c!ur+G!ur3GO1fDQ1c!ur-HfGQ1TfFQ1UfEO1fD!y>5fE!tp8E!t=%d!tp+FQ!s3%K!uV+!sW1F!sW%e!sW+GQ!s3%K!uG/H!sW,G!sW%f!uG+K!uG3KO1fHQ1f!uG-LfKQ1TfJQ1UfIO1fH!uG1!ta1HO2!{g%!tI$J!s?,I!s?'!tj0K!sG,J!tj%g!tj+N!tj3NO1fKQ1gO3O2g00?Cg00@mS1hg00BUS1ig01DbS1jQ18fM!sl&O!sl&S1kg01FIS1lfNO1O4S1mO1Q1hQ1iQ!sY6!#@v'G!#AK-nO1S1oO1S1pO1S1qO2S1rg01H0S1s!s~%!s{N4O1S1tO1S1u!t,%vO1S1wO2S1xg01IXS1y!s{N!t%+2!t~+zO1S1{!#@4&|O1S1}O2S1~g01K@S20!u&Q!#D='S21O2S22g01LhS23!smNp!sf%4O1S25O2S26g01NQS27!tZQo!tZ,8O2S29g01P:S2:!sm1g00D=S2;!vU@GQ1nO!#CU+2<O2S2=g01QbS2>fOg01SJS2?!t%$2S2@!tu-!t%9CO1S2AO2S2BQ!sh&ToS2C!sh'D!xBMG!#Ia$2E!tn,FO2S2Gg01VTS2H!vVP!sm/IO2S2Jg01X9S2K!z$TtO1S2L!su,MO2S2Ng01Y^S2O!tdQ!sm-PO2S2Qg01[FS2R!smKv!sc%SO2S2Tg01\mS2U!yhQu!tR,VO2S2Wg01^US2X!sm,!x];2Q1|!s`%YO2S2Z!sE$!x=<!~_+{O1S2[!tE'!tK'\O2g01`=S2]!sa$!|9$^g01`ZS2_!yX%O2S2`O4!s1%!s$=Q1=!ul%Q1TfMQ1UfLO1fKO3S2aQ1kQ!#5c&!sN,2aQ1rQ!#4{&!s>1xQ!#4>&!s>1~Q!#3O&!s>022Q!~x'!s>16Q!~K'!s>19Q!}t'Q1=!w0%!s>$=Q2@!s:3BQ2D!sf3GQ!{s'!s>1JQ!{D'!s>1NQ!ze'!s>1QQ!z6'!s>1TQ!yi'!s>1WQ!y:'!to-ZQ!wg$!we@fJQ1m!zU&N!yG&PO1Q1qO2Q1sfO!t:%!sF$O!sF&QO1Q1wO2Q1yfP!sF-P!sF&RO1Q1}O2Q20fQ!sF-Q!sF&SO1Q21O!wb$R!sF-R!sF&TO1Q25O2Q27fS!sF-S!sF&UO1Q28O2Q2!sR$!uj'fT!sF&VO1Q2<O2Q2>fVQ2?fU!zc$!sM'U!sM&WO1Q2A!sM%WQ2CfV!sM&!t<%V!sM&XO1Q2FO2Q2HfW!t\-W!sF&YO1Q2IO2Q2KfX!sF-X!sF&ZO1Q2MO2Q2OfY!sF-Y!sF&[O1Q2PO2Q2RfZ!sF-!}x%:f\O1Q2SO2Q2Uf[!sF-[!sF&]O1Q2VO2Q2Xf\!v+-\!sF&^O1Q2Y!#@b%!s8,\O2Q2]Q2^Q2_f]!}|&4g00daS2b!yq&1Tf]Q1Uf\O1f[O3S2c!si&_O!#@b%2dQ1lf^!zP2!sM0qO2S2eQ1s!sM%S2f!sP;wO2S2gQ1y!sP'h!sP;}O2S2iQ20!sP'j!sP:!#>d$kQ23!sP'l!sP;5O2S2mQ27!sP'n!sP;8O2S2oQ2:!sP'p!~x-!sP0<O2S2qQ2>f_Q2?!sU$2S2rO4S2s!sZ;AO2S2t!sZ&C!sZ'uO4S2v!t`;FO2S2wQ2H!t`'x!sP;IO2S2yQ2K!sP'z!sP;MO2S2{Q2O!sP'|!sP;PO2S2}Q2R!sP'~!sP;SO2S30Q2U!sP&31!sP;VO2S3!{;$!sP&3!vK8YO2S34!s8$!s;,!{B0^!#:K%35O4S36O2S37O2S38O2S39O2S3:O2S3;O2S3<O2S3=O2S3>O2S3?O2S3@O2S3AO2S3BO2S3CO2g01b?S3DQ18f]f\f[Q!{l+f?Q10!s%%g01clS3Eg00gMS3Fg01dLS3Gg01e8S3H!sI%eaS3I!s1%fJS3JQ!s%1g01fiS3KO1O1S3L!s,%MO1S3NO1O2Q!sm$Q!sh$Q3MO2S3O!s:1LO2!s1'KO2S3PO3O3O3g01gHS3QO2S3RQ3EQ3FQ!s/,G!sj1N!t7,OQ!sh%Q!sa%S!sX'!s/,g00fmQ3FO1!t8%O3O3S3TQ11!s;$g01h4!uf$0h9S3UQ10f2O2f1Q!s2%3O2O4S3Vg00hWS3WQ10O1g00i5S3Xg00iYS3Y!s;'jDS3Zg00jcS3[Q3[g00kCS3\g01hRS3]Q!sQ&Q3ZQ!sG$Q3\g00kcS3^!sB:lGS3_!tn%n<S3`!s1&_S3a!xE$3O2S3bQ!s4&!#LU%2S3cO3S3dg00mUS3eQ!s_$!sL'G!sL+fg00m2S3g!s>$RO2O3S3hO4g00oBS3iO7S3jQ!u/;1i6S3k!sB7Q!uF9Q!uA$!t['fQ!tF&FQ1AO1S3lO2O3Q3eQ3bO4Q3iO7!snBdQ!uQ,!st+q!u<%m!si&S3nO7!u9:Q!u4jBO1S3o!u4hw!u4%p!u4+q!u4~!u4%!#HV-z!#HD,3r!uHg21!uH%s!uH+t!snD!tr=!#J9+S3u!tm4S3vO7S3wO7S3xO7O7g00obS3yQ3[O1Q3X!vNV!uJ%!tW%KO2S3z!t;+{Q!t$`!sz%?O2S3|g01iZS3}Q3c!t,+~!t,a|!v9140!sua!yNA!wc%4!#Nv141!wi+!vT+42!uMgf!su+3!su,k!|4O40!t7BbQ3}!u-,O7S44!t1<{!tKR!uYGh!}&Ih!tu2!~t_h!}j'^O2S45O3S46!x+0!#48;j!t-A!sm&!zK'!s$-8!s$,g010D!sk,\O2S47g010ff0f2g011Xg0122S48g012RS49O2g0132Q!s8$3Lf0f2O2Q49O3dg0148!|p%f1O3O4S4:i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__x2!s4$4i254__x3!s4$5Q!#BC&!#fF+0f1O2S4;Q1@f2!#f4%S4<!sG$!#nm%f2Q3lO2f0!#gD$!sR+q!sR%=!#g=%!sT-o!sT6w!sT%>!sT5r!sT52!#ER$4?!#h_'2Q3u!sN%S4@O2S4AO2S4BO2!sH+1!vs$1KO2S4C!#iT$f3O2S4DQ1M!sJ&6Q4!#iA&S4EQ!#xG%=Q1VQ1Nf6!#kw%S4F!to,6f7O2S4G!s[&H!sX'!#{s%f8!#O7$4IO2Q1NQ4I!#ld->Q1@Q4I!zh&J!#jb-4GQ!sZ%>Q4Jf6!#V[-!#ki$!s+D123!s+$4!s+$5f0Q1:f`O1!#k`+\O2O1S4Kf]fAfBfCfGfKfOO9i267__arith!yY$6g01jAS4Lf\!sc,[!sc%MQ2dQ2^O4eO8Q2bQ2fQ3CQ!#I</!#Q[&f>p-!yw+0Q!#F<+Q3VQ!#Ej%!#6L;!}h=!#?<Ng01kfS4N!sB7f5O6Q3nO7S4OQ!#<g$!#82C!#<&D!#;EC!#:pD!#9bD!#95D!#8D~!#8D5m!#8DHm!#8DmmQ!#89$P!#89Hn!#89AP!#89EQ47Q4:!#7,$!#6y$!#6p$!#6h$!#6`$!#6X$i274__p!#7&$7!{m01PQ!#6N&f3Q4=O2S4QQ!#4i%4CQ!#4N$!#4<'!#4&$!#3n7qO2S4R!#3n%R!#3n4R!#3n%S!#3n2R!#3n%S!#3nf!s+$7!#~L-`O1!#8p$]O2S4T!s9'!#3~3!vh%6Q4Lf\Q4MQ2e!#3_/hQ3B!#3_0!#]j&f=p-0!#3b~!#3b14O!#L:Q!#3w96O6Q3qO7S4UQ3w!yv%S4V!#3|~!#3|~!#3|~!#3|Gp!#3|Hp!#3|mp!#3|%W!#3|Hq!#3|AW!#3|o!#3t$i284__p!sF%8!|83!#4,'4Q!#43%4Q4>O2S4XQ4A!~g%S4Y!#48PwO2S4Z!#48%Z!#484Z!#48%[!#482Z!#48%[!#48l!s+$8!#4>3o!#4>&\Q!#4A=;S4]!#4D2g!#4D/jQ3A!#4D0!#j^&f<!#4D_!~f~!~f~!~f~!~fM!#U;1}O2O3S4^!~|H4^!~|m4^!~|&_!~|I!sx@dQ3eQ!u;K_!#3Nu!#3F8!~yS}O2S4`!~y&`!~y5`!~y&a!~y3`!~y&a!~ysQ!~A5i!~A0lQ3@!~A1!#uO&f;!v,%!#?b~!#?bK4U!#?|h7O6Q!#cd$v!yM'S4b!#4;~!#4;~!#4;~!#4;Gs!#?{Hs!#?{ms!#3}%c!#3}Ht!#3SAc!#3S{i294__p!sF%9!|Z6!#@+14X!#@2%5Q4?O2Q4@!~e'S4d!#46O21O2S4e!#46%e!#464e!#46%f!#462!$G{%4f!#46r!s+$9!#@73r!#@7$Q!#@7@<S4g!#4t2k!#4t/nQ3?!#4t0!$&s&f:!#4tb!~}~!~}~!~}~!~}M!#sm15!#@:$!#jTH4!#jTm4h!#3;%i!#@:k!u;Ji!#@:|!#3]:!#33R5O2S4j!#33%j!#334j!#33%k!#332j!#33%k!#33xQ!~S5m!~S0pQ3>!~S1!$5v&f9!~S~!~S~!~S~!~S~!~SA8!~S%l!|>Il!~Snl!~S&m!~Sl!u;Jm!~S~!~Sj8O2S4n!~S&n!~S5n!~S&o!~S3n!~S&o!~S~!~S1o!~S0sQ3=g01lJS4p!~X-qQ2rf8!~T~!~T~!~T~!~T~!~TA<!~T%q!|?Iq!~Tnq!$-},5O1S4rO2S4sO3S4t!~gl!uNJt!~g~!~gj<O2S4u!~g&u!~g5uQ!v_%v!~g3u!~g&v!~g~!~g1qQ4r!~g,vQ3<Q!~b0tQ2uf7!~b~!~b~!~b~!~b~!~bAA!~b%w!|:Iw!~bnwQ!~O%x!~Ol!u;Jx!~O~!~OjAO2S4y!~O&y!~O5y!~O&z!~O3y!~O&z!~O~!~O1t!~O0xQ3;!#Ie0!$V{&f6!~S~!~S~!~S~!~S~!~SAF!~S%{!|>I{!~Sn{!#Ie%|!~Sl!u;J|!~S~!~SjFO2S4}!~S&}!~S5}!#Ie%~!~S3}!~S&~!~S~!~S1w!#Ie/zQ3:!~S1!$a~&f5!~S~!~S~!~S~!~S~!~SAI!~S$50!|>H50!~Sm50!~S%51!~Sk!u;K1!~S~!~SjIO2S5!~F$NQ52!~S452!~S%53!~S2!sZ%>Q53!~S~!~S1y!~S0|Q39!~S1!$m%&f4!~S~!~S~!~S~!~S~!~SAM!~S%4!|>I4!~Sn4!~S&5!~Sl!u;J5!~S~!~SjMO2S56!~S&6!~S56!~S&7!~S36!~S&7!~S~!~S1{!~S0~Q38!~S1!$x+&f3!~S~!~S~!~S~!~S~!~SAP!~S%8!|>I8!~Sn8!~S&9!~Sl!u;J9!~S~!~SjPO2S5:!~S&:!~S5:!~S&;!~S3:!~S&;!~S~!~S1}!~S/31Q37!~S0!%'/'f2!~S~!~S~!~S~!~S~!~SAS!~S%<!|>I<!~Sn<!~S&=!~Sl!u;J=!~S~!~SjSO2S5>!~S&>!~S5>!~S&?!~S3>!~S&?!~S~!~S030!~S03Q36!~S1!%62&f1!~S~!~S~!~S~!~S~!~SAV!~S%@!|>I@!~Sn@!~S&A!~Sl!u;JA!~S~!~SjVO2S5B!~S&B!~S5B!~S&C!~S3B!~S&C!~S~!~S12!~S+!#wL-34Q35f0!~F~!~F~!~F~!~F~!~FAY!~F%D!|1ID!~FnD!#wL$5E!~Fl!u;JE!~F~!~FjYO2S5F!~F&F!~F5F!#wL$5G!~F3F!~F&G!~F~!~F14!#wL&O4!s$?i2:3A1!vF%:i2;3A16!s3$;i2<3A1!vf%<i2=3A1!vy%=i2>3A1!w4%>i2?3A1!wG%?i2@3A1!$y%$@i2A3A10!s3$Ai2B2A9!s2$Bi2C2A!w[%Ci2D2A!tM%Di2E2A!tL%Ei2F2A!tK%Fi2G2A!tJ%Gi2H2A!tI%Hi2I2A!tH%IO4!%r@%OfNQ2aO4ei2J1D!sC$Ji2K2B!t3%Ki2L2B!t3%Lf1f0O2n201100001012!s/$00i2M2H!u1%Mi2N2B!tY%N!sX=!sR'O2B!ty%O!sR'1!sR<P2B!uA%P!s~EQ2B!ua%Q!s~ER2B!wJ%R!s~ES1H!s1$Si2T2bs!s2$Ti2U1a!s1$Ui2V1M!s1$Vi2W2st!s2$Wi2X2cx!s2$Xo").
Qed.
Lemma st_at_frameH : forall cx st M a bs,
  st_at R_segs cx st M -> wb_bounds (c_u cx) (c_p cx) a (Z.of_nat (length bs)) ->
  (a + Z.of_nat (length bs) <= c_p cx + 8 \/ st_hole (c_p cx) a (Z.of_nat (length bs))) ->
  st_at R_segs cx st (wbytes M (w64 a) bs).
Proof.
  intros cx st M a bs [Hm H] HB D. split.
  - dand HB as (B1 & B2 & B3 & B4 & B5 & B6 & B7). unfold st_hole, STATE_SIZE in *.
    apply mem_u32_frame; [exact Hm | unfold zdisj; lia_std].
  - apply st_rest_frameH; [exact H | exact HB | unfold st_hole in *; lia_std].
Qed.
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma strm_at_frameH : forall cx st M a bs,
  strm_at R_segs cx st M -> wb_bounds (c_u cx) (c_p cx) a (Z.of_nat (length bs)) ->
  (a + Z.of_nat (length bs) <= c_u cx \/ (c_u cx + 12 <= a /\ a + Z.of_nat (length bs) <= c_u cx + 24) \/ c_u cx + 36 <= a) ->
  (a + Z.of_nat (length bs) <= c_p cx + 96 \/ c_p cx + 108 <= a) -> strm_at R_segs cx st (wbytes M (w64 a) bs).
Proof.
  ltac2:(KReplay.run1z (kr_t_SBase ()) [] "#$fYp%1p%2p%3p'2g0000g016Cg001Wg004:S10g003:S11g017ig018Lg00;LS12Q!s%$g00<1S13O1O1S14O1S15!s2%6O1g01n7S17g00EdS18f4f3f2O4g01:Qg009JS19f5O1g00_:S1:f5O1f2g01<ES1;g01<eS1<Q16f1O2O1O4g00dFS1=g0083S1>g008OS1?g008mS1@Q19f!tG$0:nQ!tr'!s%1!tm&AO1!s$'S1BO1S1CO2O2Q1=Q1>Q!sp/<VS1D!sj/g00=4S1E!s4$EQ!us'FO1S1G!sy'H!s,%IO2Q!sd1!s%~!s%`B!v/,!s$~!s$+S1J!w4,?Q1:f6O1!wF0!s8$g01=ES1KO2Q!sW0f3O2S1LQ1=g01?0S1M!sl$;Q!yE%2O2O1S1NO2!st%f3Q!s3%JO2!s$,g01?LS1O!sJ&4!sf,3!z,$2S1PQ19f7!th%O!y307O1!xH'!xh$QO1S1RO2f4!tC&P!sO5!sJ$SO1S1T!tP%!su8!yl%4!vH,U!s|%!sW%!t|'5!t|,4!t|%!vT&8!sp0S!sk'V!t>/!sL3EQ!zx'O1S1WO2f5!sU%7Q18f9f8g01AXS1Xf7g01C>S1Yf6O1f5O3O4pB1000!s+%f0!x?'!uL$!t4$!|g59O1Q!|%%!xs39!xs4!sR$!xn56!s3&!xf15!xf%Z!xf+6Q!s3%!xf0!tZ0:!tZ<:!tZ4:!tZ97O2S1[!t]66!t]%\!t]+7Q!s3%!t]-!x@,8!s_,7!z>']Q19f;!z>7;O1Q!z-$8!t+&]!s?/!yv4!s<$U!sU%!tE19!tE,8!y_0<O1Q!yM3!s:$WO2f9!y6-=f<Q1Xf;Q1Yf:O1f9!y+:!tW$<!w6<=!w64=!w69:O!xj79!w3%^!w3+:Q!s3%J!xh5!t>$>!t>4>!t>9;!t>8:!t>%_!t>+;Q!s3%J!xI5<!s],;!xI'`Q19f?!xI7?!xI'<!t&&`!s?/!xI4?!xI'<!tE3=!tE,<!xI0@!xI6@!xI'=!xI-Af@Q1Xf?Q1Yf>O1f=!~O=!sh$!vo2A!vo9>!vo8=!vo%a!vo+>Q!s3%JO!}o5:fB!t&9?!t&8>!t&%b!t&+?Q!s3%J!vR3@!s[,?!wq'cQ19fC!wq7C!wq'@!t$&c!s?/!wq4C!wq'@!tE3A!tE,@!wq0D!wq6D!wq'A!wq-EfDQ1XfCQ1YfBO1fA!}<=!sh&!v[5B!v[8A!v[%d!v[+BQ!s3%J!w]1?fC!sf8B!sf%e!sf+CQ!s3%J!uz1D!sY,C!wA'fQ19fG!wA7G!wA'D!s~&f!s?/!wA4G!wA'D!wA3E!tE,D!wA0H!wA6H!wA'E!wA-IfHQ1XfGQ1YfFO1fE!|4;fE!v?8E!v?%g!v?+FQ!s3%J!v}+!sW1F!sW%h!sW+GQ!s3%J!uO/H!sW,G!vn'iQ19fK!vn7K!vn'H!s|&i!s?/!vn4K!vn'H!vn3I!tE,H!tv%j!vq+L!vq6L!vq'I!vq-MfLQ1XfKQ1YfJO1fI!vq7!v3%j!u|+J!tH,I!x8'!v00K!sG,J!v0'kQ19fN!v07N!v0'K!t0&k!s?/!v04N!v0'K!v03L!tE,K!yx0O!v,6O!v,'LO2O2g00?Cg00@mS1lg00BUS1mg00D=S1nQ18fNQ19fPO1Q1@g01o^S1ofPO1g021BS1pfO!u\%qO4S1rO1Q1lQ1mg01DbS1s!sg&@!sj+DQ15O1S1tO2S1ug00`^S1vg00a;S1w!sJ%!sz+xO4!sw'Q!t[+!sr,TO2S1y!tf$22hS1z!tf&4MS1{!sj'|!sj/!t^8AO1S1}O2S1~Q1vg0264S20!sE%!sm'21!tY::!sN%VO2S22g027ZS23!s[$!sV$!tB1:!tB+HO1S24O2S25g029AS26!s['!xJ%!}N+nQ18Q1XfNQ1YfMO1fLO3S27!u7+qO4!sN$sQ18Q27Q1uQ1x!s:&n!s:'yQ1|!sN3~Q21!sN222Q!u3'!sO,25Q!tk+!ti+fKQ1r!uR&O!vn&QO1Q1tO2Q1vQ1w!s5%pfP!uH$4!vS&!#Kz&R!x-&!s5$z!s5%{fQ!sR'!s~$Q!sR&SO1Q1}!s~%20!s5%{fR!s~0R!v~&T!wS&Q23fS!u>,fS!sF&UO1Q24O2Q26fT!#UG&aS28!w/,TQ1YfSO1fRO3S29Q19fVO1!sf$o!s0%pfU!y'%:!vr09!t~&V!u~&S2;!v%&!s\1<O4S2=!w?-!s_0TO2S2!}a%z!s8%{!s_'?O4S2@!t@;}O2S2A!vC&!s_1BO4S2C!t@4:!sM%!zz$DQ23!sU$4S2E!t-1!sM%!zl%FQ26!sM'GO2S2HO2S2IO2S2JO2g01lJS2KQ18fTfSfR!tk'2:f5Q10!s%+g01clS2Lg00gMS2Mg01dLS2Ng01e8S2O!sI%eaS2P!s1%fJS2QQ!s%4g01fiS2RO1O1S2!#QA&2TO1S2!ur$Q!sr$Q!sm$Q2!vz$V!s:1SO2!s1'RO2S2WO3O3O3g01gHS2XO2Q2LQ2MQ2N!s^1U!t',VQ!s\%Q2XO2S2Y!sX'Yg00fmQ2MO1O3O3S2ZO3S2[Q11!s:$g01h4S2\!sj$\!u^$0h9S2]Q10f4O2f2g02:hQ10O1O4f1Q!s@%3O2O4S2^g00hWS2_!sF$g00i5S2`g00iYS2a!s;'jDS2bg00jcS2cQ2cg00kCS2dg01hRS2eQ!sQ&Q2bQ!sG$Q2dg00kcS2f!sB:lGS2g!t|%n<S2h!s1&_S2i!xK$3O2S2jQ!s4&2!#]U$2S2kO3S2lg00mUS2m!sF'E!sF+n!}C$oBS2oO7S2pQ!tl;1i6S2q!sB7Q!u'9Q!t~$Q!ty$Q2ng00m2S2r!tN$RO2O3Q2mQ2jO4Q2oO7!skBl!sS$!sq&Q!sl&TO2O3S2s!si&S2t!snD!sh2U!tV4S2uO7O7S2vg00obS2wQ2cO1Q2`!uqV!u+%!t9%JO2S2x!t4+yQ!t$`!sz%?O2S2zg01iZS2{Q2k!t,+|!t,az!v22}!sua!w<%!z9%4O2S2~!u8'!#dr-E!#c@0!s;+!#eb&!s$9S30O2S31!x6&!w$+32!u&g!y@+IO2S33!t344!w-g!t92CO2O3!t0+5!t0,!}4:!s=:}!tJBjQ2{!uA,O7S36!sr<y!tKS!ulFn!uY+!}kCn!tx2Q!#46^!w+'tO2S38O3S39!xB0!#5W9Q2p!t-A!sm&!|B'!s$-8!s$/g010D!sm,dO2S3:g010ff0f2g011Xg0122S3;g012RS3<O2g0132Q!s8$3Lf0f2O2Q3<O3dg0148!uE$?f1O3O4S3=i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123i244__x2!s4$4i254__x3!s4$5i264__x4!s4$6Q1!#??+!#M%+0f1O2S3>f2O2S3?!#N9-f2!#N4$0!#M+$3!s:'TO!sR$!#Y`&!s:$U!sN%S3A!sC%B!sA&1!uq$1JO2S3C!#P7$f3O2S3DQ1L!sJ&7Q30!sK+E!s;+!#b{'S3F!s;$?Q!#es$C!t1%G!tw$=Q1[Q1Mf7!#TS%S3H!u7,7f8O2S3I!sm&J!sX'>Q1?f9O2Q1Mf9!#U4-!s\$9!z&&K!#Qk-3I!sW%>Q3Kf7!#IX+O2!#Rk-!s+D123!s+$4!s+$5!s+$6f0Q1:fWO1Q19!s,%!#Q\&SO2O1S3LfTf8f9f:f>fBfJfNO;S3Mi277__arith!y0$7g01jAS3NfS!sh,R!sh%O!#H@,4eO8Q28Q2=Q2Jg01b?S3P!#Eb+2;Q2<f4!yE0!#Bl+Q2^Q!#B'%!#6@;v!#6bC!#<;D!#;VD!#;%C!#9GD!#8\D!#7tD!#7'~!#7'439!#B]G39!#7$l39!#>:,4O1S3QO2S3RO3S3S!#70H!#BRD!uNKS!#7ZGQ3:Q3=!#6N$!#6B$!#69$!#61$!#6%$!#5y$!#5q53BQ3CQ!#4O$3EQ3FQ!#3q$!#3_$!#3K0Q3KO2Q1MQ!#33%!#3M,Q3KQ!vH%T!#3N0!sZ&>Q3T!#3OrQ3M!~h%Q!~c$3OQ2;Q3Q!~P,@Q2IQ!#Q/-2>Q2?f3p-0!~N^!#<n<e!{eNg01k!xj8f6O6Q!#JI$!#Ia$3U!#3g~!#3g~!#3g~!#3gh!#N['!sSBs!#CimsQ!#C^$V!#3THt!#3&AV!#3&wi284__p!#BU$8!|?31OQ!#As&f4Q3@O2Q!#AA&W!#3UM!#?d$TO2S3X!#3_%X!#3_4X!#@/%Y!#3_2X!#3_%Y!#3_r!s+$8!#~}-WO!#kZ%TO2!#@L1!#@=5<S3Z!#4H2>!#?r/CQ2HQ!#?m/AQ2Bf2!#4H_!#3/~!#3/~!#3/~!#3/k!#N]1}O2O3S3[!#=^H[!#@-m[Q!#?s$\!#?sk!u;J\!#3ow!#3g8!#3MU}O2S3]!#3M%]!#3M4]!#@-%^!#3M2]!#3M%^!#3MxQ!~j5A!#@4/EQ2G!#@40!#k=&f1!~k1Z!#@5e!x~E!{Q3V!{Q%_!xg&S3`!#;,G!sf+W!#cK3O7S3a!#4Z~!#4ZL!u@I!#`M5b!#4pC7!tJg~Q!#`d5c!#5r~!#5rT!y1+!#3GA_!#5\m_!#A{%d!#5\G!zqC!sm&!#N#~!#3w&!#\1&!$&],f2!$&X$0!#Ax$e!#5Q+!sE%6!#[x-fQ1[Q!#ZX'!#[{+g!#5uAVO2S3h!#5u%h!#5u4h!#BD%i!#5u2!$1d%3i!#[Nv!#B8%:!#B$+7!#B$'FfJO;S3j!#6<2D!#B$'!#Aw/!#y{&f!#Ax1!#63N!#4D~!#4DN!#3df!#3+~!#3+V!#8e124!#9M$k!#3BHk!#3Bmk!#Ax%l!#Axk!u;Jl!#3l~!#3l$!#3D-!#32$!~xC24O2S3m!~x&m!~x5m!#Ao%n!~x3m!~x&n!#Zwt!~S4F!#Ai&O4!s$'i292A!#Dn$9i2:2A!v-%:i2;2A!v@%;i2<2A!vR%<i2=2A!vd%=i2>2A!#R;$>O4!$=S%PfOQ27O4ei2?2D!sP%?i2@2D!sP%@i2A2B7!s2$Ai2B2B!tL%Bf1f0O2n201100001012!s/$00i2C2H0!sL$Ci2D2B!tr%D!sX=!sR'E2B!u:%E!sR'1!sR<F2B!uZ%F!s~EG2B!uP%G!s~EH2B!up%H!s~EI1H!s1$Ii2J2bs!s2$Ji2K1a!s1$Ki2L1M!s1$Li2M2st!s2$Mi2N2cx!s2$No").
Qed.
(* [comment removed for export] *)
Lemma rom_ok_frame1 : forall M a bs,
  rom_ok M -> (0 <= a /\ a + Z.of_nat (length bs) <= two64) -> zdisj a (Z.of_nat (length bs)) ROM_LO (ROM_HI - ROM_LO) ->
  rom_ok (wbytes M (w64 a) bs).
Proof. intros M a bs H [B1 B2] D. apply rom_ok_frame; assumption. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition s_std (cx : ictx) (fin : Z -> Z) (M : mem) : Prop :=
  rom_ok M /\
  mem_wr R_segs M (c_u cx + -1024) 1232 /\      (* [comment removed for export] *)
  mem_wr R_segs M (c_p cx) STATE_SIZE /\
  mem_wr R_segs M (c_ob cx) (c_osz cx) /\
  mem_wr R_segs M (c_w cx) (wsz cx) /\          (* [comment removed for export] *)
  i_frame cx M /\ i_cst R_segs cx M /\ i_hooks cx M /\
  mem_arr 1 R_segs M (c_q cx) (c_n cx) fin.

(* [comment removed for export] *)
End FXG.
Ltac open_std H :=
  dand H as (ROM & Wstk & Wp & Wob & Ww & FRM & CST & HK & Hin).
Ltac close_std := unfold s_std; icx_cbn; split_conj; assumption.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
End FXG.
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
Ltac zmem_transport_loop_SBase M a bs :=
  repeat match goal with
  | H : i_frame ?cx M |- _ =>
      first [ apply (i_frame_frame1 cx M a bs) in H;
              [| zwb_x a | unfold i_frame_ok; icx_cbn; zlen_norm; zlia ]
            | idtac "WARNING: i_frame dropped at store" a; clear H ]
  | H : i_cst ?segs ?cx M |- _ =>
      first [ apply (i_cst_frame1 cx M a bs) in H;
              [| zwb_x a | icx_cbn; zlen_norm; zlia | icx_cbn; zlen_norm; zlia ]
            | idtac "WARNING: i_cst dropped at store" a; clear H ]
  | H : i_hooks ?cx M |- _ =>
      first [ apply (i_hooks_frame1 cx M a bs) in H;
              [| zwb_x a | icx_cbn; zlen_norm; zlia ]
            | idtac "WARNING: i_hooks dropped at store" a; clear H ]
  | H : st_at ?segs ?cx ?st M |- _ =>
      first [ apply (st_at_frameH cx st M a bs) in H;
              [| zwb_x a | unfold st_hole; icx_cbn; zlen_norm; zlia ]
            | idtac "NOTE: st_at dropped at store (open it before writing state fields)" a; clear H ]
  | H : st_rest ?segs ?cx ?st M |- _ =>
      first [ apply (st_rest_frameH cx st M a bs) in H;
              [| zwb_x a | unfold st_hole; icx_cbn; zlen_norm; zlia ]
            | idtac "NOTE: st_rest dropped at store (open it before writing state fields other than mode)" a; clear H ]
  | H : strm_at ?segs ?cx ?st M |- _ =>
      first [ apply (strm_at_frameH cx st M a bs) in H;
              [| zwb_x a | icx_cbn; zlen_norm; zlia | icx_cbn; zlen_norm; zlia ]
            | idtac "NOTE: strm_at dropped at store" a; clear H ]
  | H : s_ret ?cx ?st M |- _ =>
      first [ unfold s_ret in H; apply (mem_u64_frame _ M a bs) in H; [|icx_cbn; zdisj_tac]; change (s_ret cx st (wbytes M (w64 a) bs)) in H
            | idtac "NOTE: s_ret dropped at store" a; clear H ]
  | H : s_out ?cx ?st M |- _ =>
      first [ unfold s_out in H; apply (mem_u64_frame _ M a bs) in H; [|icx_cbn; zdisj_tac]; change (s_out cx st (wbytes M (w64 a) bs)) in H
            | idtac "NOTE: s_out dropped at store" a; clear H ]
  | H : mem_arr ?k ?segs M ?base ?n ?f |- _ =>
      first [ apply (mem_arr_frame segs k M base n f a bs) in H; [|unfold zdisj; zlen_norm; zlia]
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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PropExec.FPState}.
(* [comment removed for export] *)
End FXG.
Ltac zmem_transport M a bs ::=
  zwb_pre M a bs; zxfer_pre a bs;
  zmem_transport_loop_SBase M a bs;
  zxfer_post a; zwb_post a.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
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
      first [ apply (i_frame_magreeL cx Mo Mn _ HA) in H; [| icx_cbn; zlia | icx_cbn; zlia | icx_cbn; disj_all_tac | icx_cbn; disj_all_tac | icx_cbn; disj_all_tac | icx_cbn; disj_all_tac ]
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
  | H : s_out ?cx ?st Mo |- _ =>
      first [ unfold s_out in H; apply (mem_u64_magreeL1 _ Mo Mn _ _ _ HA) in H; [|solve [icx_cbn; zsideL]]; change (s_out cx st Mn) in H
            | idtac "zreattachL: dropped s_out"; clear H ]
  end;
  repeat match goal with
  | H : mem_arr ?k ?segs Mo ?base ?n ?f |- _ =>
      first [ apply (mem_arr_magreeL segs k Mo Mn _ base n f HA) in H; [| disj_all_tac ]
            | idtac "zreattachL: dropped mem_arr at" base; clear H ]
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
End FXG.
Ltac open_cx CX :=
  let CXl := fresh "CXl" in
  dand CX as (CXl & AL & SEP);
  unfold ctx_lin in CXl; icx_cbn; cbv [FRA STATE_SIZE WIN_SIZE ROM_LO_ALL ROMHI_S] in CXl; destr_conj CXl.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Ltac disj_all_tac ::= solve [ cbv [N_LENS N_CODES N_WORK STATE_SIZE WIN_SIZE ZS_SIZE FRA]; zconj_norm; repeat split; first [ exact I | zlia ] ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Ltac zkeysb := zkeys; cbv [ROMHI_S FR_INF FR_UW FR_IT FR_IF FR_AD] in *.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Ltac zgetl_nil := repeat match goal with H : zget_l ?R [] ?k = _ |- _ => cbv beta iota delta [zget_l alookup] in H end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Ltac fp_cbv_in H := unfold fp_loop, fp_win, fp_lib in H; icx_cbn; cbv [FRA ZS_OFF ZS_SIZE STATE_SIZE WIN_SIZE] in H.
Ltac fp_frame_init fp M :=
  pose proof (mpostL_stable R_segs M fp ltac:(unfold fp_loop, fp_win, fp_lib; icx_cbn; cbv [FRA ZS_OFF ZS_SIZE STATE_SIZE WIN_SIZE]; ranges_ok_tac)) as HST;
  assert (HAG : framed (fun X => mpostL R_segs M X fp) M) by (apply mpostL_refl);
  fp_cbv_in HST; fp_cbv_in HAG.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PropExec.FPState}.
(* [comment removed for export] *)
End FXG.
Ltac fp_frame_from HP0 :=
  lazymatch type of HP0 with mpostL ?segs ?M0 ?M ?fp =>
    let HST := fresh "HST" in let HAG := fresh "HAG" in
    pose proof (mpostL_stable segs M0 fp ltac:(unfold fp_loop, fp_win, fp_lib; icx_cbn; cbv [FRA ZS_OFF ZS_SIZE STATE_SIZE WIN_SIZE]; ranges_ok_tac)) as HST;
    change (framed (fun X => mpostL segs M0 X fp) M) in HP0; rename HP0 into HAG;
    fp_cbv_in HST; fp_cbv_in HAG
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PropExec.FPState}.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section K.
Variables (cx : ictx) (fin : Z -> Z) (MD : Model) (T : TSet) (M0 : mem).

(* [comment removed for export] *)
Definition k_mem (st : ist) (lf cf : Z -> Z) (M : mem) : Prop :=
  s_std cx fin M /\ st_at R_segs cx st M /\ s_ret cx st M /\ s_out cx st M /\
  mem_arr 2 R_segs M (c_p cx + 168) N_LENS lf /\ mem_arr 4 R_segs M (c_p cx + 1384) N_CODES cf /\
  mpostL R_segs M0 M (fp_loop cx).

(* [comment removed for export] *)
Definition KDISP (B : Z) : Prop :=
  forall (R : tree Z) (M : mem) (st : ist) (lf cf : Z -> Z),
    sinv cx st lf cf -> meas cx st < B -> s_regs_disp cx st R [] -> k_mem st lf cf M ->
    realizes R_segs (zcfg R_segs L_DISP (zupd R []) M MD) T.
(* [comment removed for export] *)
Definition KDISP10 (B : Z) : Prop :=
  forall (R : tree Z) (M : mem) (st : ist) (lf cf : Z -> Z),
    sinv cx st lf cf -> meas cx st < B -> s_regs_d10 cx st R [] -> k_mem st lf cf M ->
    realizes R_segs (zcfg R_segs L_DISP10 (zupd R []) M MD) T.
(* [comment removed for export] *)
Definition KD0 (B : Z) : Prop :=
  forall (R : tree Z) (M : mem) (st : ist) (lf cf : Z -> Z),
    sinv cx st lf cf -> meas cx st < B -> s_regs_d0 cx st R [] -> k_mem st lf cf M ->
    realizes R_segs (zcfg R_segs L_DISP0 (zupd R []) M MD) T.
(* [comment removed for export] *)
Definition KSETMODE (B : Z) : Prop :=
  forall (R : tree Z) (M : mem) (st : ist) (m : Z) (lf cf : Z -> Z),
    sinv cx st lf cf -> meas cx st < B -> s_regs_d0 cx st R [] ->
    s_std cx fin M -> mem_u32 R_segs M (c_p cx + 8) m -> st_rest R_segs cx st M -> s_ret cx st M -> s_out cx st M ->
    mem_arr 2 R_segs M (c_p cx + 168) N_LENS lf -> mem_arr 4 R_segs M (c_p cx + 1384) N_CODES cf ->
    mpostL R_segs M0 M (fp_loop cx) ->
    realizes R_segs (zcfg R_segs L_SETMODE (zupd R []) M MD) T.
(* [comment removed for export] *)
Definition s_regs_reload (st : ist) (R : tree Z) (wantA1 leftS0 : bool) : Prop :=
  zget R kSP = c_u cx + -240 /\ zget R kGP = c_K cx kGP /\ zget R kTP = c_K cx kTP /\
  zget R kS0 = c_p cx /\ zget R kA0 = c_u cx /\ (wantA1 = false -> zget R kA1 = 0) /\
  zget R kS6 = 16209 /\ (leftS0 = false -> zget R kRA = c_p cx + 168) /\
  zget R kS10 = c_q cx + t_cin st /\ zget R kS9 = c_n cx - t_cin st /\
  zget R kS4 = c_ob cx + t_cout st /\
  zget R kS3 = c_osz cx - t_cout st /\
  zget R kS8 = t_hold st /\ zget R kS1 = t_bits st /\ zget R kS7 = t_out st.
Definition KRELOAD_A1 (B : Z) : Prop :=
  forall (R : tree Z) (M : mem) (st : ist) (lf cf : Z -> Z),
    sinv cx st lf cf -> meas cx st < B -> s_regs_reload st R true true -> k_mem st lf cf M ->
    realizes R_segs (zcfg R_segs L_RELOAD_A1 (zupd R []) M MD) T.
Definition KRELOAD_RA (B : Z) : Prop :=
  forall (R : tree Z) (M : mem) (st : ist) (lf cf : Z -> Z),
    sinv cx st lf cf -> meas cx st < B -> s_regs_reload st R false true -> k_mem st lf cf M ->
    realizes R_segs (zcfg R_segs L_RELOAD_RA (zupd R []) M MD) T.
Definition KRELOAD (B : Z) : Prop :=
  forall (R : tree Z) (M : mem) (st : ist) (lf cf : Z -> Z),
    sinv cx st lf cf -> meas cx st < B -> s_regs_reload st R false false -> k_mem st lf cf M ->
    realizes R_segs (zcfg R_segs L_RELOAD (zupd R []) M MD) T.
(* [comment removed for export] *)
Definition bad_of (st : ist) : ist :=
  IST BAD (t_last st) (t_flags st) (t_cin st) (t_cout st) (t_hold st) (t_bits st) (t_out st) (t_ret st)
      (t_length st) (t_offset st) (t_extra st) (t_lc st) (t_dc st) (t_lb st) (t_db st)
      (t_ncode st) (t_nlen st) (t_ndist st) (t_shave st) (t_nx st) (t_whave st) (t_wnext st).
Definition KBADMSG_S11 (B : Z) : Prop :=     (* [comment removed for export] *)
  forall (R : tree Z) (M : mem) (st : ist) (lf cf : Z -> Z),
    sinv cx (bad_of st) lf cf -> meas cx (bad_of st) < B -> s_regs_disp cx st R [] ->
    0 <= zget R kA2 < two64 -> k_mem st lf cf M ->
    realizes R_segs (zcfg R_segs L_BADMSG_S11 (zupd R []) M MD) T.
Definition KBADMSG_S10 (B : Z) : Prop :=     (* [comment removed for export] *)
  forall (R : tree Z) (M : mem) (st : ist) (lf cf : Z -> Z),
    sinv cx (bad_of st) lf cf -> meas cx (bad_of st) < B -> s_regs_d10 cx st R [] ->
    0 <= zget R kA2 < two64 -> k_mem st lf cf M ->
    realizes R_segs (zcfg R_segs L_BADMSG_S10 (zupd R []) M MD) T.
(* [comment removed for export] *)
Definition KBADMSG_A3 (B : Z) : Prop :=
  forall (R : tree Z) (M : mem) (st : ist) (lf cf : Z -> Z),
    sinv cx (bad_of st) lf cf -> meas cx (bad_of st) < B ->
    s_fix cx R [] -> zget R kS10 = c_q cx + t_cin st -> zget R kA2 = c_n cx - t_cin st ->
    zget R kS4 = c_ob cx + t_cout st -> zget R kS3 = c_osz cx - t_cout st ->
    zget R kS8 = t_hold st -> zget R kS1 = t_bits st -> zget R kS7 = t_out st ->
    0 <= zget R kA3 < two64 -> k_mem st lf cf M ->
    realizes R_segs (zcfg R_segs L_BADMSG_A3 (zupd R []) M MD) T.

(* [comment removed for export] *)
Definition KLEAVE : Prop :=
  forall (R : tree Z) (M : mem) (st : ist) (rv : Z) (lf cf : Z -> Z),
    sinv cx st lf cf -> s_regs_leave cx st rv R [] ->
    s_std cx fin M -> st_at R_segs cx st M -> s_out cx st M ->
    mem_arr 2 R_segs M (c_p cx + 168) N_LENS lf -> mem_arr 4 R_segs M (c_p cx + 1384) N_CODES cf ->
    mpostL R_segs M0 M (fp_loop cx) ->
    realizes R_segs (zcfg R_segs L_LEAVE (zupd R []) M MD) T.
(* [comment removed for export] *)
Definition KLEAVE_LD : Prop :=
  forall (R : tree Z) (M : mem) (st : ist) (lf cf : Z -> Z),
    sinv cx st lf cf -> s_regs_leave_ld cx st R [] ->
    s_std cx fin M -> st_at R_segs cx st M -> s_ret cx st M -> s_out cx st M ->
    mem_arr 2 R_segs M (c_p cx + 168) N_LENS lf -> mem_arr 4 R_segs M (c_p cx + 1384) N_CODES cf ->
    mpostL R_segs M0 M (fp_loop cx) ->
    realizes R_segs (zcfg R_segs L_LEAVE_LD (zupd R []) M MD) T.
(* [comment removed for export] *)
Definition KRET : Prop :=
  forall (R : tree Z) (M : mem) (rc m : Z),
    rc mod two64 <> 0 -> s_regs_ret cx rc R [] -> s_std cx fin M ->
    mem_u32 R_segs M (c_p cx + 8) m -> reach m ->      (* [comment removed for export] *)
    mpostL R_segs M0 M (fp_loop cx) ->
    realizes R_segs (zcfg R_segs L_RET (zupd R []) M MD) T.
End K.

End FXG.
Ltac open_kmem H := dand H as (STD & SAT & SRET & SOUT & Hlens & Hcodes & HP0).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PropExec.FPState}.

(* [comment removed for export] *)
Definition KALL (cx : ictx) (fin : Z -> Z) (MD : Model) (T : TSet) (M0 : mem) (B : Z) : Prop :=
  KDISP cx fin MD T M0 B /\ KDISP10 cx fin MD T M0 B /\ KD0 cx fin MD T M0 B /\ KSETMODE cx fin MD T M0 B /\
  KRELOAD_A1 cx fin MD T M0 B /\ KRELOAD_RA cx fin MD T M0 B /\ KRELOAD cx fin MD T M0 B /\
  KBADMSG_S11 cx fin MD T M0 B /\ KBADMSG_S10 cx fin MD T M0 B /\ KBADMSG_A3 cx fin MD T M0 B /\
  KLEAVE cx fin MD T M0 /\ KLEAVE_LD cx fin MD T M0 /\ KRET cx fin MD T M0.
End FXG.
Ltac open_K H := dand H as (KD & KD10 & KD00 & KSM & KRA1 & KRRA & KRL & KB11 & KB10 & KBA3 & KL & KLL & KRT).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.zlib_uncompress_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PropExec.FPState}.

Lemma KALL_mono : forall cx fin MD T M0 B B', B' <= B -> KALL cx fin MD T M0 B -> KALL cx fin MD T M0 B'.
Proof.
  intros cx fin MD T M0 B B' HB K. open_K K.
  unfold KALL, KDISP, KDISP10, KD0, KSETMODE, KRELOAD_A1, KRELOAD_RA, KRELOAD, KBADMSG_S11, KBADMSG_S10, KBADMSG_A3 in *.
  split_conj; try assumption; intros; first [eapply KD | eapply KD10 | eapply KD00 | eapply KSM | eapply KRA1 | eapply KRRA | eapply KRL
                                             | eapply KB11 | eapply KB10 | eapply KBA3]; try eassumption; lia_std.
Qed.

(* [comment removed for export] *)
Definition arm_stmt (L X : Z) : Prop :=
  forall (cx : ictx) (fin : Z -> Z) (MD : Model) (T : TSet) (M0 : mem)
         (Rb : tree Z) (l : list (positive * Z)) (M : mem) (st : ist) (lf cf : Z -> Z),
    ctx_ok ROMHI_S cx -> m_halted MD = None -> (forall i, 0 <= i < c_n cx -> 0 <= fin i < 256) ->
    t_mode st = X -> sinv cx st lf cf ->
    s_regs_arm cx st Rb l -> k_mem cx fin M0 st lf cf M ->
    KALL cx fin MD T M0 (meas cx st) ->
    realizes R_segs (zcfg R_segs L (zupd Rb l) M MD) T.

(* [comment removed for export] *)
Definition arm_stmt_ob (L X : Z) : Prop :=
  forall (cx : ictx) (fin : Z -> Z) (MD : Model) (T : TSet) (M0 : mem)
         (Rb : tree Z) (l : list (positive * Z)) (M : mem) (st : ist) (lf cf : Z -> Z),
    ctx_ok ROMHI_S cx -> c_ob cx + c_osz cx <= c_u cx - FRA ->
    m_halted MD = None -> (forall i, 0 <= i < c_n cx -> 0 <= fin i < 256) ->
    t_mode st = X -> sinv cx st lf cf ->
    s_regs_arm cx st Rb l -> k_mem cx fin M0 st lf cf M ->
    KALL cx fin MD T M0 (meas cx st) ->
    realizes R_segs (zcfg R_segs L (zupd Rb l) M MD) T.
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition memcpy_spec_s : Prop := memcpy_spec_at R_segs A_MEMCPY.
Definition itable_spec_s : Prop := itable_spec_at R_segs L_ITABLE FR_IT.
Definition ifast_spec_s : Prop := ifast_spec_at R_segs L_IFAST FR_IF.
(* [comment removed for export] *)
Definition adler32_spec_s : Prop := adler32_spec_at R_segs A_ADLER32 FR_AD rom_ok.
Definition adler32_null_spec_s : Prop := adler32_null0_spec_at R_segs A_ADLER32.
End FXG.
